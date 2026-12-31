module

public import MobilityMatters.Survey.LinearSearch.TwoSpeedsLowerRows
public import MobilityMatters.Survey.LinearSearch.TwoSpeedsWireless

@[expose] public section

/-!
# Two wireless robots of speeds `1` and `v`: the lower bound of Theorem 4.8 (11 Nov 2026)

A finite version of [Bampas2019Speeds] §4.2 (Lemma 4.4, Corollary 4.5, Lemma 4.6) over the runs
`TwoSpeedsChain.BRuns` (wireless causality).  The claim: `T ≥ τ_w(v)`, the smaller of the ratios
of `A*` and `B*` divided by `v`, i.e. `v T ≥ (1+3v)/(1−v)` for `v ≤ √17 − 4` and
`v T ≥ (2 + v + √(v²+8v))/2` above.  The finite statements are in `proof/linear-search-rows.md`
("The wireless lower bound").

Part W1: the constants, Lemma 4.4 (finite), Corollary 4.5.
-/

namespace MobilityMatters.Survey.LinearSearch.TwoSpeedsChain

open MobilityMatters.Search
open MobilityMatters.Assemble.Search
open MobilityMatters.Formalization
open MobilityMatters.Survey.LinearSearch.TwoSpeedsWireless (vp ratioB sqrt_facts vp_pos vp_le_one
  vp_eq wratio)

namespace BRuns

/-! ## W1. The constants -/

/-- `v τ_B = 1 + v + v'`. -/
theorem ratioB_eq {v : ℝ} : ratioB v = 1 + v + vp v := by
  unfold ratioB vp; ring

/-- **`τ_A ≤ τ_B` exactly up to `√17 − 4`**: `(1+3v)/(1−v) ≤ ratioB v ↔ v² + 8v ≤ 1`. -/
theorem A_le_B {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (h : v ^ 2 + 8 * v ≤ 1) :
    (1 + 3 * v) / (1 - v) ≤ ratioB v := by
  obtain ⟨hs, hlt, hle⟩ := sqrt_facts hv0 hv1.le
  set r := Real.sqrt (v ^ 2 + 8 * v) with hr
  rw [div_le_iff₀ (by linarith)]
  unfold ratioB
  rw [← hr]
  -- `7v + v² ≤ (1 − v) r`, by squares
  have hsq : (7 * v + v ^ 2) ^ 2 ≤ ((1 - v) * r) ^ 2 := by
    rw [mul_pow, hs]; nlinarith
  have h1 : 7 * v + v ^ 2 ≤ (1 - v) * r :=
    (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      two_ne_zero).mp hsq
  nlinarith

/-- **`τ_B ≤ τ_A` exactly above `√17 − 4`**: `ratioB v ≤ (1+3v)/(1−v)` when
`1 ≤ v ^ 2 + 8 * v`, for `0 < v` and `v < 1`. The converse direction, `A_le_B`, holds when
`v ^ 2 + 8 * v ≤ 1`. -/
theorem B_le_A {v : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (h : 1 ≤ v ^ 2 + 8 * v) :
    ratioB v ≤ (1 + 3 * v) / (1 - v) := by
  obtain ⟨hs, hlt, hle⟩ := sqrt_facts hv0 hv1.le
  set r := Real.sqrt (v ^ 2 + 8 * v) with hr
  rw [le_div_iff₀ (by linarith)]
  unfold ratioB
  rw [← hr]
  have hsq : ((1 - v) * r) ^ 2 ≤ (7 * v + v ^ 2) ^ 2 := by
    rw [mul_pow, hs]; nlinarith
  have h1 : (1 - v) * r ≤ 7 * v + v ^ 2 :=
    (pow_le_pow_iff_left₀ (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)
      two_ne_zero).mp hsq
  nlinarith

/-- The threshold in the generated form: `v ≤ √17 − 4 ↔ v² + 8v ≤ 1` (for `v > 0`). -/
theorem thr_iff {v : ℝ} (hv0 : 0 < v) : v ≤ Real.sqrt 17 - 4 ↔ v ^ 2 + 8 * v ≤ 1 := by
  have h17 := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  have h0 := Real.sqrt_nonneg 17
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **The wireless ratio is at most both**: `wratio v ≤ ratioB v` and, for `v < 1`,
`wratio v ≤ (1+3v)/(1−v)`. -/
theorem wratio_le {v : ℝ} (hv0 : 0 < v) :
    wratio v ≤ ratioB v ∧ (v < 1 → wratio v ≤ (1 + 3 * v) / (1 - v)) := by
  unfold wratio
  split_ifs with h
  · have h' := (thr_iff hv0).mp h
    have hv1' : v < 1 := by nlinarith
    exact ⟨A_le_B hv0 hv1' h', fun _ => le_rfl⟩
  · have h' : 1 ≤ v ^ 2 + 8 * v := by
      by_contra hno; push Not at hno; exact h ((thr_iff hv0).mpr hno.le)
    exact ⟨le_rfl, fun hv => B_le_A hv0 hv h'⟩

/-! ## W2. Lemma 4.4, finite -/

variable (R : BRuns)

/-- **Lemma 4.4, finite.**  Robot `Γ` is at ratio `≥ θ` at arbitrarily late times; eventually
every robot is at ratio `≤ W'` and the other robot at ratio `≤ V`.  Then either the step of
Lemma 3.3 (the robot `Γ` itself found the opposite point) or the other robot found it:
`1 + θ + 2W' ≤ cW'(1 − θ)` or `1 + θ ≤ V(c − 1)`. -/
theorem lemma44 {c θ W' V : ℝ} (Γ : Fin 2) (hTc : R.T < c) (hc1 : 1 < c)
    (hfreq : ∀ S, ∃ s, S ≤ s ∧ 0 ≤ s ∧ θ * s ≤ |R.ref Γ s|)
    (hev : ∃ S, ∀ h, S ≤ h → ∀ j, |R.ref j h| ≤ W' * h)
    (hoth : ∃ S, ∀ h, S ≤ h → ∀ j, j ≠ Γ → |R.ref j h| ≤ V * h) :
    1 + θ + W' + 1 * W' ≤ 1 * c * W' * (1 - θ) ∨ 1 + θ ≤ V * (c - 1) := by
  obtain ⟨S0, hS0⟩ := hev
  obtain ⟨S1, hS1⟩ := hoth
  set B := max (max S0 S1) 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  have hc0 : 0 < c - 1 := by linarith
  obtain ⟨s, hsS, hs0, hθs⟩ := hfreq (B * (c - 1) + 1)
  have hs : 0 < s := by nlinarith
  set a := R.ref Γ s with ha
  set d := |a| with hd
  set m := (s + d) / (c - 1) with hmdef
  have hmeq : m * (1 * c - 1) = 1 * s + d := by rw [hmdef]; field_simp
  have hmB : B ≤ m := by rw [hmdef, le_div_iff₀ hc0]; nlinarith [abs_nonneg a]
  have hm0 : 0 < m := by linarith
  set y : ℝ := if 0 ≤ a then -m else m with hy
  have hyabs : |y| = m := by rw [hy]; split_ifs <;> simp [abs_of_pos hm0]
  have hay : |a - y| = d + m := by
    rw [hy, hd]
    split_ifs with h
    · rw [abs_of_nonneg h, sub_neg_eq_add, abs_of_nonneg (by linarith)]
    · rw [not_le] at h
      rw [abs_of_neg h, abs_of_neg (by linarith)]
      ring
  have hy1 : 1 ≤ |y| := by rw [hyabs]; linarith
  obtain ⟨tq, htq0, htqT, ⟨j, hj⟩, hmin⟩ := R.first_visit hy1
  rw [hyabs] at htqT
  -- the opposite point was found by `s`
  have htqs : tq ≤ s := by
    by_contra hlt
    push Not at hlt
    have hnv : ¬ R.Vis y s := by
      rintro ⟨j', h', hh'0, hh's, hj'⟩
      exact hmin j' h' hh'0 (by linarith) hj'
    obtain ⟨t', ht'0, ht'T, ht'y⟩ := R.solve y hy1 Γ
    rw [hyabs] at ht'T
    have hpy := (R.pos_eq_iff hy1 Γ ht'0 y).mp ht'y
    have hst : s < t' := by
      by_contra hle; push Not at hle
      exact hnv ⟨Γ, t', ht'0, hle, by rw [← R.agree_unvisited hy1 hs0 hnv Γ ht'0 hle]; exact hpy⟩
    have hl := R.pos_lip hy1 Γ hs0 hst.le
    rw [hpy, R.agree_unvisited hy1 hs0 hnv Γ hs0 le_rfl, ← ha, abs_sub_comm, hay] at hl
    have : R.T * m < c * m := mul_lt_mul_of_pos_right hTc hm0
    have e : c * m = s + d + m := by linarith
    linarith
  have hmtq : m ≤ tq := by
    have := R.ref_le j htq0; rw [hj, hyabs] at this; exact this
  by_cases hjΓ : j = Γ
  · left
    subst hjΓ
    have htrav : tq ≤ s - d - m := by
      have := R.ref_lip j htq0 htqs
      rw [hj, ← ha, hay] at this
      linarith
    have hW := hS0 tq (by linarith [le_max_left S0 S1, le_max_left (max S0 S1) 1]) j
    rw [hj, hyabs] at hW
    have hW0 : 0 ≤ W' := by
      by_contra hneg; push Not at hneg
      have : W' * tq < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    exact step_algebra hs hθs (by linarith) hmeq hW0
      (hW.trans (mul_le_mul_of_nonneg_left htrav hW0))
  · right
    have hV := hS1 tq (by linarith [le_max_right S0 S1, le_max_left (max S0 S1) 1]) j hjΓ
    rw [hj, hyabs] at hV
    have hV0 : 0 ≤ V := by
      by_contra hneg; push Not at hneg
      have : V * tq < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    have h1 : m ≤ V * s := hV.trans (mul_le_mul_of_nonneg_left htqs hV0)
    have h2 : s + θ * s ≤ V * s * (c - 1) := by
      have := mul_le_mul_of_nonneg_right h1 hc0.le
      nlinarith
    have h3 : s * (1 + θ) ≤ s * (V * (c - 1)) := by nlinarith
    exact le_of_mul_le_mul_left h3 hs

/-- From `∀ ε small, g₁ ε ≥ 0 ∨ g₂ ε ≥ 0`, the same at `0` (continuity). -/
theorem limit_or (g1 g2 : ℝ → ℝ) (h1 : ContinuousAt g1 0) (h2 : ContinuousAt g2 0) {ε0 : ℝ}
    (hε0 : 0 < ε0) (h : ∀ ε, 0 < ε → ε < ε0 → 0 ≤ g1 ε ∨ 0 ≤ g2 ε) : 0 ≤ g1 0 ∨ 0 ≤ g2 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨n1, n2⟩ := hno
  have e1 : ∀ᶠ ε in nhds 0, g1 ε < 0 := h1.eventually (gt_mem_nhds n1)
  have e2 : ∀ᶠ ε in nhds 0, g2 ε < 0 := h2.eventually (gt_mem_nhds n2)
  have e3 : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), ε ∈ Set.Ioo 0 ε0 := Ioo_mem_nhdsGT hε0
  obtain ⟨ε, ⟨hg1, hg2⟩, hε⟩ := ((e1.and e2).filter_mono nhdsWithin_le_nhds |>.and e3).exists
  rcases h ε hε.1 hε.2 with h' | h' <;> linarith

/-- **Lemma 4.4 + Corollary 4.5** (finite): with `T < c < τ_w`, the larger progress `W` is below
`max(v', W*)`. -/
theorem w_bound {c : ℝ} (hTc : R.T < c) (hcw : R.v * c < wratio R.v) :
    max (R.prog 0) (R.prog 1) < max (vp R.v) (WS R.v) := by
  have hv0 := R.hv0
  have hv1 := R.hv1
  set W := max (R.prog 0) (R.prog 1) with hWdef
  have hT1 : 1 < R.T := by have := R.vT_gt; nlinarith
  have hc1 : 1 < c := by linarith
  have hW0 : 0 ≤ W := (R.prog_nonneg 0).trans (le_max_left _ _)
  -- which robot has the larger progress
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Fin 2, R.prog Γ = W := by
    rcases le_total (R.prog 1) (R.prog 0) with h | h
    · exact ⟨0, (max_eq_left h).symm⟩
    · exact ⟨1, (max_eq_right h).symm⟩
  -- the other robot's bound: `v` for the slow one, `W` (≤ v) for the fast one when `Γ` is slow
  have hoth : ∀ ε, 0 < ε → ∃ S, ∀ h, S ≤ h → ∀ j, j ≠ Γ → |R.ref j h| ≤ (R.v + ε) * h := by
    intro ε hε
    obtain ⟨S, hS⟩ := R.both_eventually hε
    refine ⟨max S 0, fun h hh j hj => ?_⟩
    have hh0 : 0 ≤ h := (le_max_right _ _).trans hh
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with hj' | hj' <;> subst hj'
    · -- `j = 0`, so `Γ = 1` and `W = prog 1 ≤ v`
      have hΓ1 : Γ = 1 := by
        rcases Fin.exists_fin_two.mp ⟨Γ, rfl⟩ with h | h
        · exact absurd h.symm hj
        · exact h
      subst hΓ1
      have hWv : W ≤ R.v := hΓ ▸ R.prog_slow
      exact (hS h ((le_max_left _ _).trans hh) 0).trans
        (mul_le_mul_of_nonneg_right (by linarith) hh0)
    · exact (R.ref_le_slow hh0).trans (mul_le_mul_of_nonneg_right (by linarith) hh0)
  have hg := limit_or
    (fun ε => 1 * c * (W + ε) * (1 - (W - ε)) - (1 + (W - ε) + (W + ε) + 1 * (W + ε)))
    (fun ε => (R.v + ε) * (c - 1) - (1 + (W - ε)))
    (by fun_prop) (by fun_prop) one_pos (fun ε hε _ => by
      have := R.lemma44 (c := c) (θ := W - ε) (W' := W + ε) (V := R.v + ε) Γ hTc hc1
        (fun S => by
          obtain ⟨t, h1, h2, h3⟩ := R.prog_frequently Γ hε S
          exact ⟨t, h1, h2, by rw [← hΓ]; exact h3⟩)
        (R.both_eventually hε) (hoth ε hε)
      rcases this with h | h
      · left; show 0 ≤ _; linarith
      · right; show 0 ≤ _; linarith)
  simp only [add_zero, sub_zero, one_mul] at hg
  have hvp := vp_pos hv0 hv1
  rcases hg with hA | hB
  · -- `c W(1−W) ≥ 1 + 3W`: then `W` lies strictly between `v` and `W*`
    have hWW : 0 < W * (1 - W) := by
      by_contra hno; push Not at hno
      have : c * W * (1 - W) ≤ 0 := by nlinarith
      linarith
    rcases lt_or_eq_of_le hv1 with hv1' | hveq
    · have hcA : R.v * c < (1 + 3 * R.v) / (1 - R.v) :=
        lt_of_lt_of_le hcw ((wratio_le hv0).2 hv1')
      have hcτ : c < tauS R.v := by
        have e : (1 + 3 * R.v) / (1 - R.v) = R.v * tauS R.v := by
          unfold tauS; field_simp
        rw [e] at hcA
        exact lt_of_mul_lt_mul_left hcA hv0.le
      have hτ : 0 < tauS R.v := by
        unfold tauS; apply div_pos (by linarith); nlinarith
      have hlt : 1 + 3 * W < tauS R.v * W * (1 - W) := by
        have : c * (W * (1 - W)) < tauS R.v * (W * (1 - W)) := mul_lt_mul_of_pos_right hcτ hWW
        nlinarith
      have hq := quad_id hv0 hv1' W
      have hneg : (W - R.v) * (W - WS R.v) < 0 := by nlinarith
      have hvvp : R.v ≤ vp R.v := by
        have := vp_eq hv0 hv1; nlinarith
      rcases le_or_gt W (WS R.v) with h | h
      · rcases lt_or_eq_of_le h with h' | h'
        · exact lt_of_lt_of_le h' (le_max_right _ _)
        · rw [h'] at hneg; simp at hneg
      · -- `W > W*`, so `W < v ≤ v'`
        have : W < R.v := by
          by_contra hno; push Not at hno
          have : 0 ≤ (W - R.v) * (W - WS R.v) := mul_nonneg (by linarith) (by linarith)
          linarith
        exact lt_of_lt_of_le (lt_of_lt_of_le this hvvp) (le_max_left _ _)
    · -- `v = 1`: `c < 3 ≤ 9 ≤ (1+3W)/(W(1−W))`
      exfalso
      have hcB : c < 3 := by
        have h1 := (wratio_le (v := 1) one_pos).1
        have hr : ratioB 1 = 3 := by
          unfold ratioB
          rw [show (1 : ℝ) ^ 2 + 8 * 1 = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          norm_num
        rw [hveq] at hcw
        linarith
      nlinarith [sq_nonneg (3 * W - 1)]
  · -- `(v + 0)(c − 1) ≥ 1 + W`: `W ≤ v(c − 1) − 1 < v'`
    have hcB : R.v * c < ratioB R.v := lt_of_lt_of_le hcw (wratio_le hv0).1
    rw [ratioB_eq] at hcB
    have : W < vp R.v := by nlinarith
    exact lt_of_lt_of_le this (le_max_left _ _)

/-! ## W3. Case (ii): the fast robot is always the first visitor far out (Corollary 3.9) -/

/-- In case (ii) the fast robot leads: `w₁ ≤ w₀`. -/
theorem lead_prog {D0 : ℝ} (hL : R.Lead D0) : R.prog 1 ≤ R.prog 0 := by
  by_contra hno
  push Not at hno
  set ε := (R.prog 1 - R.prog 0) / 3 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨S, hS0, hS⟩ := R.prog_eventually 0 hε0
  have hp1 : 0 < R.prog 1 - ε := by rw [hε]; linarith [R.prog_nonneg 0]
  obtain ⟨s, hsS, hs0, hs⟩ := R.prog_frequently 1 hε0 (max S (max D0 1) / (R.prog 1 - ε) + 1)
  have hsB : max S (max D0 1) ≤ (R.prog 1 - ε) * s := by
    have := (div_le_iff₀ hp1).mp (show max S (max D0 1) / (R.prog 1 - ε) ≤ s by linarith)
    linarith
  have hD0 : D0 ≤ |R.ref 1 s| := by
    linarith [le_max_left D0 1, le_max_right S (max D0 1)]
  obtain ⟨h', hh'0, hh's, hh'⟩ := hL _ hD0 s hs0 rfl
  have hfar : (R.prog 1 - ε) * s ≤ |R.ref 0 h'| := by rw [hh']; exact hs
  have hh'S : S ≤ h' := by
    have := R.ref_le 0 hh'0
    linarith [le_max_left S (max D0 1)]
  have := hS h' hh'S
  have h1 : (R.prog 1 - ε) * h' ≤ (R.prog 1 - ε) * s := mul_le_mul_of_nonneg_left hh's hp1.le
  have h2 : 0 < h' := by
    have := R.ref_le 0 hh'0; linarith [le_max_right (1 : ℝ) D0, le_max_right D0 1,
      le_max_right S (max D0 1)]
  have : (R.prog 1 - ε) * h' ≤ (R.prog 0 + ε) * h' := by linarith
  have := le_of_mul_le_mul_right this h2
  rw [hε] at this
  linarith

/-- In case (ii), the single fast robot meets every deadline: `1 + 3w₀ ≤ T w₀(1 − w₀)`. -/
theorem single_bound {D0 : ℝ} (hL : R.Lead D0) :
    1 + 3 * R.prog 0 ≤ R.T * R.prog 0 * (1 - R.prog 0) := by
  have hT1 : 1 < R.T := by
    have h1 := R.vT_gt; have h2 := R.hv1; have h3 := R.hv0
    by_contra hno; push Not at hno
    nlinarith
  by_contra h
  push Not at h
  obtain ⟨p, -, hp1, hpnv⟩ := R.late_points hL hT1 h 1
  exact hpnv (R.vis_deadline hp1)

/-- The core of case (ii), from the facts on the fast robot's progress. -/
theorem case_ii_core {c D0 : ℝ} (hv3 : R.v ≤ 1 / 3) (hTc : R.T < c) (hcτ : c < tauS R.v)
    (hvc : 1 < R.v * c) (hL : R.Lead D0) (hle : R.prog 1 ≤ R.prog 0)
    (hvW : R.v < R.prog 0) (hWS : R.prog 0 < WS R.v) : False := by
  have hv0 := R.hv0
  have hW0 : 0 < R.prog 0 := lt_trans hv0 hvW
  have hW1 : R.prog 0 < 1 := by
    have : WS R.v ≤ 1 := by unfold WS; rw [div_le_one (by linarith)]; linarith
    linarith
  have hWW : 0 < R.prog 0 * (1 - R.prog 0) := mul_pos hW0 (by linarith)
  set F := (1 + 3 * R.prog 0) / (R.prog 0 * (1 - R.prog 0)) with hFdef
  have hFeq : F * (R.prog 0 * (1 - R.prog 0)) = 1 + 3 * R.prog 0 := by
    rw [hFdef, div_mul_cancel₀ _ hWW.ne']
  have hF1 : 1 < F := by rw [hFdef, lt_div_iff₀ hWW]; nlinarith
  set ε0 := min 1 ((F - 1) / 2) with hε0
  have hε00 : 0 < ε0 := lt_min one_pos (by linarith)
  have hg := limit_nonneg (fun ε => (R.v * c - 1) * (1 + (R.prog 0 + ε) * (F - ε)) -
      2 * R.v * (1 + R.prog 0 + ε) * (F - ε)) (by fun_prop) hε00 (fun ε hε hεlt => by
    show 0 ≤ _
    have hεF : ε < (F - 1) / 2 := lt_of_lt_of_le hεlt (min_le_right _ _)
    have := R.case_ii_eps hv3 hTc hvc hL hle hW0 hW1 hFeq hε (by linarith)
    linarith)
  simp only [add_zero, sub_zero] at hg
  exact final_arith hv0 hv3 hvW hWS hcτ hFeq (by linarith)

/-- `ratioB v ≤ 9v` from `v = 1/3` on. -/
theorem ratioB_le_nine {v : ℝ} (hv : 1 / 3 ≤ v) (hv1 : v ≤ 1) : ratioB v ≤ 9 * v := by
  have hv0 : 0 < v := by linarith
  obtain ⟨hs, hlt, hle⟩ := sqrt_facts hv0 hv1
  unfold ratioB
  have : Real.sqrt (v ^ 2 + 8 * v) ≤ 17 * v - 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  linarith

/-- **Case (ii) is impossible** (wireless). -/
theorem w_case_ii {c D0 : ℝ} (hTc : R.T < c) (hcw : R.v * c < wratio R.v) (hvc : 1 < R.v * c)
    (hL : R.Lead D0) : False := by
  have hv0 := R.hv0
  have hv1 := R.hv1
  have hle := R.lead_prog hL
  have hs := R.single_bound hL
  set W := R.prog 0 with hWdef
  have hWW : 0 < W * (1 - W) := by
    by_contra hno; push Not at hno
    have hT0 : 0 < R.T := by have := R.vT_gt; nlinarith
    have : R.T * W * (1 - W) ≤ 0 := by nlinarith
    linarith [R.prog_nonneg 0]
  -- `T ≥ (1+3W)/(W(1−W)) ≥ 9`
  have hT9 : 9 ≤ R.T := by
    have h9 : 9 * (W * (1 - W)) ≤ 1 + 3 * W := by nlinarith [sq_nonneg (3 * W - 1)]
    nlinarith
  rcases lt_or_ge R.v (1 / 3) with hv3 | hv3
  · have hcA : R.v * c < (1 + 3 * R.v) / (1 - R.v) :=
      lt_of_lt_of_le hcw ((wratio_le hv0).2 (by linarith))
    have hcτ : c < tauS R.v := by
      have e : (1 + 3 * R.v) / (1 - R.v) = R.v * tauS R.v := by
        unfold tauS; field_simp
      rw [e] at hcA
      exact lt_of_mul_lt_mul_left hcA hv0.le
    have hv1' : R.v < 1 := by linarith
    have hτ : 0 < tauS R.v := by unfold tauS; apply div_pos (by linarith); nlinarith
    have hlt : 1 + 3 * W < tauS R.v * W * (1 - W) := by
      have : R.T * (W * (1 - W)) < tauS R.v * (W * (1 - W)) :=
        mul_lt_mul_of_pos_right (lt_trans hTc hcτ) hWW
      nlinarith
    have hq := quad_id hv0 hv1' W
    have hneg : (W - R.v) * (W - WS R.v) < 0 := by nlinarith
    have hWS : R.v ≤ WS R.v := by
      unfold WS; rw [le_div_iff₀ (by linarith)]; nlinarith
    have hvW : R.v < W ∧ W < WS R.v := by
      rcases lt_or_ge W R.v with h | h
      · have : 0 < (W - R.v) * (W - WS R.v) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
        linarith
      · rcases lt_or_ge W (WS R.v) with h' | h'
        · refine ⟨lt_of_le_of_ne h ?_, h'⟩
          intro heq; rw [← heq] at hneg; simp at hneg
        · have : 0 ≤ (W - R.v) * (W - WS R.v) := mul_nonneg (by linarith) (by linarith)
          linarith
    exact R.case_ii_core hv3.le hTc hcτ hvc hL hle hvW.1 hvW.2
  · have h1 := (wratio_le hv0).1
    have h2 := ratioB_le_nine hv3 hv1
    nlinarith

/-! ## W4a. The visited extents -/

/-- The signed positions on the side `σ` visited by `t`. -/
def extSet (σ t : ℝ) : Set ℝ := {a | ∃ (j : Fin 2) (h : ℝ), 0 ≤ h ∧ h ≤ t ∧ a = σ * R.ref j h}

/-- **The extent** visited on the side `σ` (`σ = ±1`) by the time `t`. -/
noncomputable def ext (σ t : ℝ) : ℝ := sSup (R.extSet σ t)

/-- A side. -/
def Side (σ : ℝ) : Prop := σ = 1 ∨ σ = -1

/-- For a side `σ` (`Side σ`, i.e. `σ = 1` or `σ = -1`), multiplying `a` by `σ` does not
change its absolute value. -/
theorem side_abs {σ : ℝ} (hσ : Side σ) (a : ℝ) : |σ * a| = |a| := by
  rcases hσ with h | h <;> subst h <;> simp

/-- For a side `σ` (`Side σ`, i.e. `σ = 1` or `σ = -1`), `σ * σ = 1`. -/
theorem side_sq {σ : ℝ} (hσ : Side σ) : σ * σ = 1 := by rcases hσ with h | h <;> subst h <;> norm_num

/-- At time `0` every robot is at position `0` (`R.ref_zero`), so `0 ∈ R.extSet σ t` whenever
`0 ≤ t`; no hypothesis on `σ` is needed, since `σ * 0 = 0`. -/
theorem zero_mem_ext {σ t : ℝ} (ht : 0 ≤ t) : (0 : ℝ) ∈ R.extSet σ t :=
  ⟨0, 0, le_rfl, ht, by rw [R.ref_zero, mul_zero]⟩

/-- `R.extSet σ t` is bounded above by `t`: every signed position `σ * R.ref j h` with
`0 ≤ h ≤ t` has absolute value at most `h`, hence at most `t`, using `Side σ` via `side_abs`. -/
theorem ext_bdd {σ t : ℝ} (hσ : Side σ) : BddAbove (R.extSet σ t) := ⟨t, by
  rintro a ⟨j, h, hh0, hht, rfl⟩
  have := R.ref_le j hh0
  have := le_abs_self (σ * R.ref j h)
  rw [side_abs hσ] at this
  linarith⟩

/-- A signed position `σ * R.ref j h` visited at a time `h` with `0 ≤ h ≤ t` lies in
`R.extSet σ t`, so it is at most its supremum `R.ext σ t`. -/
theorem le_ext {σ t : ℝ} (hσ : Side σ) (j : Fin 2) {h : ℝ} (hh0 : 0 ≤ h) (hht : h ≤ t) :
    σ * R.ref j h ≤ R.ext σ t := le_csSup (R.ext_bdd hσ) ⟨j, h, hh0, hht, rfl⟩

/-- The extent `R.ext σ t` is nonnegative for `0 ≤ t`: `0 ∈ R.extSet σ t` by `zero_mem_ext`,
so `0` is at most its supremum. -/
theorem ext_nonneg {σ t : ℝ} (hσ : Side σ) (ht : 0 ≤ t) : 0 ≤ R.ext σ t :=
  le_csSup (R.ext_bdd hσ) (R.zero_mem_ext ht)

/-- The extent `R.ext σ t` is at most `t` for `0 ≤ t`: every element of `R.extSet σ t` is at
most `t` (as in `ext_bdd`), and the set is nonempty via `zero_mem_ext`. -/
theorem ext_le {σ t : ℝ} (hσ : Side σ) (ht : 0 ≤ t) : R.ext σ t ≤ t := by
  apply csSup_le ⟨0, R.zero_mem_ext ht⟩
  rintro a ⟨j, h, hh0, hht, rfl⟩
  have := R.ref_le j hh0
  have := le_abs_self (σ * R.ref j h)
  rw [side_abs hσ] at this
  linarith

/-- Beyond the extent nothing is visited. -/
theorem beyond_ext {σ t a : ℝ} (hσ : Side σ) (ha : R.ext σ t < a) : ¬ R.Vis (σ * a) t := by
  rintro ⟨j, h, hh0, hht, hj⟩
  have := R.le_ext hσ j hh0 hht
  rw [hj, ← mul_assoc, side_sq hσ, one_mul] at this
  linarith

/-- The extent is monotone in time: if `0 ≤ t` and `t ≤ t'`, then `R.ext σ t ≤ R.ext σ t'`,
since every position counted in `R.extSet σ t` is also counted in `R.extSet σ t'`. -/
theorem ext_mono {σ t t' : ℝ} (hσ : Side σ) (ht : 0 ≤ t) (htt' : t ≤ t') :
    R.ext σ t ≤ R.ext σ t' := by
  apply csSup_le ⟨0, R.zero_mem_ext ht⟩
  rintro a ⟨j, h, hh0, hht, rfl⟩
  exact R.le_ext hσ j hh0 (hht.trans htt')

/-- **The extent grows at unit speed at most.** -/
theorem ext_lip {σ t t' : ℝ} (hσ : Side σ) (ht : 0 ≤ t) (htt' : t ≤ t') :
    R.ext σ t' ≤ R.ext σ t + (t' - t) := by
  apply csSup_le ⟨0, R.zero_mem_ext (ht.trans htt')⟩
  rintro a ⟨j, h, hh0, hht, rfl⟩
  rcases le_total h t with hle | hle
  · have := R.le_ext hσ j hh0 hle; linarith
  · have h1 := R.ref_lip j ht hle
    have h2 := R.le_ext hσ j ht le_rfl
    have h3 : σ * R.ref j h - σ * R.ref j t ≤ |R.ref j h - R.ref j t| := by
      rw [← mul_sub, ← side_abs hσ (R.ref j h - R.ref j t)]; exact le_abs_self _
    linarith

/-- `R.ext σ` is continuous on `Set.Icc a b` when `0 ≤ a`, from `ext_lip` (growth at unit
speed at most) and `ext_mono` in each direction. -/
theorem ext_cont {σ : ℝ} (hσ : Side σ) (a b : ℝ) (ha : 0 ≤ a) :
    ContinuousOn (R.ext σ) (Set.Icc a b) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε, hε, fun y hy hxy => ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  rcases le_total x y with h | h
  · have := R.ext_lip hσ (ha.trans hx.1) h
    have := R.ext_mono hσ (ha.trans hx.1) h
    rw [abs_of_nonneg (by linarith)]; rw [abs_of_nonneg (by linarith)] at hxy; linarith
  · have := R.ext_lip hσ (ha.trans hy.1) h
    have := R.ext_mono hσ (ha.trans hy.1) h
    rw [abs_of_nonpos (by linarith)]; rw [abs_of_nonpos (by linarith)] at hxy; linarith

/-- **The extent is attained** (when positive). -/
theorem ext_attained {σ t : ℝ} (hσ : Side σ) (ht : 0 ≤ t) :
    ∃ (j : Fin 2) (h : ℝ), 0 ≤ h ∧ h ≤ t ∧ σ * R.ref j h = R.ext σ t := by
  have hmax : ∀ j : Fin 2, ∃ h ∈ Set.Icc 0 t, ∀ h' ∈ Set.Icc 0 t,
      σ * R.ref j h' ≤ σ * R.ref j h := by
    intro j
    have hc : ContinuousOn (fun h => σ * R.ref j h) (Set.Icc 0 t) :=
      continuousOn_const.mul (R.ref_cont j t)
    obtain ⟨h, hh, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, ht⟩ hc
    exact ⟨h, hh, fun h' hh' => hmax hh'⟩
  obtain ⟨h0, hh0, hm0⟩ := hmax 0
  obtain ⟨h1, hh1, hm1⟩ := hmax 1
  have hle : ∀ a ∈ R.extSet σ t, a ≤ max (σ * R.ref 0 h0) (σ * R.ref 1 h1) := by
    rintro a ⟨j, h, hh, hht, rfl⟩
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with hj | hj <;> subst hj
    · exact (hm0 h ⟨hh, hht⟩).trans (le_max_left _ _)
    · exact (hm1 h ⟨hh, hht⟩).trans (le_max_right _ _)
  have hext : R.ext σ t = max (σ * R.ref 0 h0) (σ * R.ref 1 h1) := by
    apply le_antisymm (csSup_le ⟨0, R.zero_mem_ext ht⟩ hle)
    rcases le_total (σ * R.ref 0 h0) (σ * R.ref 1 h1) with h | h
    · rw [max_eq_right h]; exact R.le_ext hσ 1 hh1.1 hh1.2
    · rw [max_eq_left h]; exact R.le_ext hσ 0 hh0.1 hh0.2
  rcases le_total (σ * R.ref 0 h0) (σ * R.ref 1 h1) with h | h
  · exact ⟨1, h1, hh1.1, hh1.2, by rw [hext, max_eq_right h]⟩
  · exact ⟨0, h0, hh0.1, hh0.2, by rw [hext, max_eq_left h]⟩

/-- **Everything up to the extent is visited.** -/
theorem below_ext {σ t a : ℝ} (hσ : Side σ) (ht : 0 ≤ t) (ha0 : 0 ≤ a) (ha : a ≤ R.ext σ t) :
    R.Vis (σ * a) t := by
  obtain ⟨j, h, hh0, hht, hj⟩ := R.ext_attained hσ ht
  have hc := R.ref_cont j h
  have hz := R.ref_zero j
  rcases hσ with hs | hs <;> subst hs
  · obtain ⟨h', hh', hjh'⟩ := intermediate_value_Icc hh0 hc (show 1 * a ∈ Set.Icc (R.ref j 0)
      (R.ref j h) by rw [hz]; constructor <;> linarith)
    exact ⟨j, h', hh'.1, hh'.2.trans hht, hjh'⟩
  · obtain ⟨h', hh', hjh'⟩ := intermediate_value_Icc' hh0 hc (show -1 * a ∈ Set.Icc (R.ref j h)
      (R.ref j 0) by rw [hz]; constructor <;> linarith)
    exact ⟨j, h', hh'.1, hh'.2.trans hht, hjh'⟩

/-- **The slow robot's reach on both sides** (Lemma 3.8, one time): if `σa` and `−σb`
(`a, b ≥ 1`) are not visited by `t`, then `2t + (a + b)/v ≤ T(a + b)`. -/
theorem reach2 {σ t a b : ℝ} (hσ : Side σ) (ht : 0 ≤ t) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hva : ¬ R.Vis (σ * a) t) (hvb : ¬ R.Vis (-σ * b) t) :
    2 * t + (a + b) / R.v ≤ R.T * (a + b) := by
  have hv0 := R.hv0
  have h1 := R.reach (y := σ * a) (by rw [side_abs hσ, abs_of_pos (by linarith)]; exact ha) ht hva
  have h2 := R.reach (y := -σ * b) (by
    rw [show -σ * b = σ * (-b) by ring, side_abs hσ, abs_neg, abs_of_pos (by linarith)]; exact hb)
    ht hvb
  rw [side_abs hσ a, abs_of_pos (show (0:ℝ) < a by linarith)] at h1
  rw [show -σ * b = σ * (-b) by ring, side_abs hσ (-b), abs_neg,
    abs_of_pos (show (0:ℝ) < b by linarith)] at h2
  rw [show σ * -b = -σ * b by ring] at h2
  have hsep : a + b ≤ |σ * a - R.ref 1 t| + |-σ * b - R.ref 1 t| := by
    have e : |σ * a - -σ * b| = a + b := by
      rw [show σ * a - -σ * b = σ * (a + b) by ring, side_abs hσ, abs_of_pos (by linarith)]
    rw [← e]
    have := abs_sub_le (σ * a) (R.ref 1 t) (-σ * b)
    rw [abs_sub_comm (R.ref 1 t)] at this
    exact this
  have hsum : (a + b) / R.v ≤ |σ * a - R.ref 1 t| / R.v + |-σ * b - R.ref 1 t| / R.v := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hsep hv0.le
  have e : R.T * a + R.T * b = R.T * (a + b) := by ring
  linarith

/-! ## W4b. The slow robot's frontier times and the minimiser of `Δ` -/

/-- The slow robot is on the frontier of the visited part at `t`. -/
def Fr (t : ℝ) : Prop := R.ref 1 t = R.ext 1 t ∨ -R.ref 1 t = R.ext (-1) t

/-- `Δ(t) = |D(t)| − κ t`. -/
noncomputable def Δ (κ t : ℝ) : ℝ := R.ext 1 t + R.ext (-1) t - κ * t

/-- `1` is a side: `Side 1` holds by its first disjunct. -/
theorem side_one : Side 1 := Or.inl rfl
/-- `-1` is a side: `Side (-1)` holds by its second disjunct. -/
theorem side_neg : Side (-1) := Or.inr rfl

/-- **Lemma 3.8 at every time**: `|D(t)| ≥ 2vt/(vT−1) − 2`. -/
theorem ext_sum_ge {t : ℝ} (ht : 0 ≤ t) :
    2 * R.v * t / (R.v * R.T - 1) - 2 ≤ R.ext 1 t + R.ext (-1) t := by
  have hv0 := R.hv0
  have hvT := R.vT_gt
  have h1 := R.ext_nonneg side_one ht
  have h2 := R.ext_nonneg side_neg ht
  have hr := R.reach2 (σ := 1) (a := R.ext 1 t + 1) (b := R.ext (-1) t + 1) side_one ht
    (by linarith) (by linarith) (R.beyond_ext side_one (by linarith))
    (by rw [show -(1:ℝ) = -1 by ring]; exact R.beyond_ext side_neg (by linarith))
  set E := R.ext 1 t + R.ext (-1) t with hE
  have e : (R.ext 1 t + 1 + (R.ext (-1) t + 1)) = E + 2 := by rw [hE]; ring
  rw [e] at hr
  have h3 : 2 * R.v * t + (E + 2) ≤ R.v * R.T * (E + 2) := by
    have := mul_le_mul_of_nonneg_left hr hv0.le
    have e2 : R.v * (2 * t + (E + 2) / R.v) = 2 * R.v * t + (E + 2) := by field_simp
    nlinarith
  rw [div_sub' (by linarith), div_le_iff₀ (by linarith)]
  nlinarith

/-- **A minimiser of `Δ` over the frontier times from `t₀` on**, when the slow robot is on the
frontier at arbitrarily late times and `κ < 2v/(vT−1)`. -/
theorem exists_min {κ t0 : ℝ} (ht0 : 0 ≤ t0) (hκ : κ < 2 * R.v / (R.v * R.T - 1))
    (hfr : ∀ S, ∃ t, S ≤ t ∧ R.Fr t) :
    ∃ t, t0 ≤ t ∧ R.Fr t ∧ ∀ t', t0 ≤ t' → R.Fr t' → R.Δ κ t ≤ R.Δ κ t' := by
  have hv0 := R.hv0
  have hvT := R.vT_gt
  set κ0 := 2 * R.v / (R.v * R.T - 1) - κ with hκ0
  have hκ00 : 0 < κ0 := by rw [hκ0]; linarith
  have hlow : ∀ s, 0 ≤ s → κ0 * s - 2 ≤ R.Δ κ s := by
    intro s hs
    have := R.ext_sum_ge hs
    unfold Δ
    rw [hκ0]
    have e : 2 * R.v * s / (R.v * R.T - 1) = 2 * R.v / (R.v * R.T - 1) * s := by ring
    nlinarith
  obtain ⟨t1, ht1, hFr1⟩ := hfr t0
  set L := max t1 ((R.Δ κ t1 + 2) / κ0) + 1 with hL
  have hL1 : t1 < L := by rw [hL]; linarith [le_max_left t1 ((R.Δ κ t1 + 2) / κ0)]
  set K := {s ∈ Set.Icc t0 L | R.Fr s} with hK
  have hcont1 : ContinuousOn (fun s => R.ref 1 s - R.ext 1 s) (Set.Icc t0 L) :=
    ((R.ref_cont 1 L).mono (Set.Icc_subset_Icc_left ht0)).sub (R.ext_cont side_one t0 L ht0)
  have hcont2 : ContinuousOn (fun s => -R.ref 1 s - R.ext (-1) s) (Set.Icc t0 L) :=
    ((R.ref_cont 1 L).mono (Set.Icc_subset_Icc_left ht0)).neg.sub (R.ext_cont side_neg t0 L ht0)
  have hKeq : K = (Set.Icc t0 L ∩ (fun s => R.ref 1 s - R.ext 1 s) ⁻¹' {0}) ∪
      (Set.Icc t0 L ∩ (fun s => -R.ref 1 s - R.ext (-1) s) ⁻¹' {0}) := by
    ext s
    simp only [hK, Fr, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, sub_eq_zero]
    tauto
  have hKc : IsClosed K := by
    rw [hKeq]
    exact (hcont1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).union
      (hcont2.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
  have hKk : IsCompact K := isCompact_Icc.of_isClosed_subset hKc (fun s hs => hs.1)
  have hKne : K.Nonempty := ⟨t1, ⟨ht1, hL1.le⟩, hFr1⟩
  have hΔc : ContinuousOn (R.Δ κ) K := by
    have : ContinuousOn (R.Δ κ) (Set.Icc t0 L) := by
      unfold Δ
      exact ((R.ext_cont side_one t0 L ht0).add (R.ext_cont side_neg t0 L ht0)).sub
        (continuousOn_const.mul continuousOn_id)
    exact this.mono (fun s hs => hs.1)
  obtain ⟨t, htK, hmin⟩ := hKk.exists_isMinOn hKne hΔc
  refine ⟨t, htK.1.1, htK.2, fun t' ht' hFr' => ?_⟩
  rcases le_or_gt t' L with hle | hgt
  · exact hmin ⟨⟨ht', hle⟩, hFr'⟩
  · have h1 : R.Δ κ t ≤ R.Δ κ t1 := hmin ⟨⟨ht1, hL1.le⟩, hFr1⟩
    have h2 := hlow t' (ht0.trans ht')
    have h3 : (R.Δ κ t1 + 2) / κ0 < t' := by
      have := le_max_right t1 ((R.Δ κ t1 + 2) / κ0); linarith
    rw [div_lt_iff₀ hκ00] at h3
    linarith

/-! ## W4c. Lemma 4.6 -/

/-- Any robot reaches every point not yet visited in time (speed `1`). -/
theorem reach_any {y : ℝ} (hy : 1 ≤ |y|) {t : ℝ} (ht0 : 0 ≤ t) (hv : ¬ R.Vis y t) (j : Fin 2) :
    t + |y - R.ref j t| ≤ R.T * |y| := by
  obtain ⟨t', ht'0, ht'T, ht'y⟩ := R.solve y hy j
  have hpy := (R.pos_eq_iff hy j ht'0 y).mp ht'y
  have htt' : t < t' := by
    by_contra hle
    push Not at hle
    apply hv
    exact ⟨j, t', ht'0, hle, by rw [← R.agree_unvisited hy ht0 hv j ht'0 hle]; exact hpy⟩
  have hl := R.pos_lip hy j ht0 htt'.le
  rw [hpy, R.agree_unvisited hy ht0 hv j ht0 le_rfl] at hl
  linarith

theorem side_neg_of {σ : ℝ} (hσ : Side σ) : Side (-σ) := by
  rcases hσ with h | h <;> subst h
  · exact Or.inr rfl
  · exact Or.inl (by norm_num)

theorem fr_of_side {σ t : ℝ} (hσ : Side σ) (h : σ * R.ref 1 t = R.ext σ t) : R.Fr t := by
  rcases hσ with hs | hs <;> subst hs
  · left; simpa using h
  · right; simpa using h

theorem side_of_fr {t : ℝ} (h : R.Fr t) : ∃ σ, Side σ ∧ σ * R.ref 1 t = R.ext σ t := by
  rcases h with h | h
  · exact ⟨1, side_one, by simpa using h⟩
  · exact ⟨-1, side_neg, by simpa using h⟩

theorem Δ_side {σ : ℝ} (hσ : Side σ) (κ t : ℝ) :
    R.Δ κ t = R.ext σ t + R.ext (-σ) t - κ * t := by
  unfold Δ
  rcases hσ with h | h <;> subst h
  · rfl
  · rw [neg_neg]; ring

/-- No crossing of `q` without visiting it. -/
theorem no_cross {σ d t t' : ℝ} (hσ : Side σ) (ht : 0 ≤ t) (htt' : t ≤ t')
    (hd : R.ext σ t ≤ d) (hno : ∀ h, t ≤ h → h < t' → ∀ j, R.ref j h ≠ σ * d) :
    R.ext σ t' ≤ d := by
  by_contra hgt
  push Not at hgt
  obtain ⟨j, h, hh0, hht', hj⟩ := R.ext_attained hσ (ht.trans htt')
  have hht : t < h := by
    by_contra hle; push Not at hle
    have := R.le_ext hσ j hh0 hle
    linarith
  have hjt := R.le_ext hσ j ht le_rfl
  have hc : ContinuousOn (fun x => σ * R.ref j x) (Set.Icc t h) :=
    continuousOn_const.mul ((R.ref_cont j h).mono (Set.Icc_subset_Icc_left ht))
  obtain ⟨h'', hh'', hj''⟩ := intermediate_value_Icc hht.le hc
    (show d ∈ Set.Icc (σ * R.ref j t) (σ * R.ref j h) by constructor <;> linarith)
  have hlt : h'' < h := by
    rcases lt_or_eq_of_le hh''.2 with h1 | h1
    · exact h1
    · simp only at hj''; rw [h1] at hj''; linarith
  apply hno h'' hh''.1 (lt_of_lt_of_le hlt hht') j
  have := congrArg (fun x => σ * x) hj''
  simp only at this
  rw [← mul_assoc, side_sq hσ, one_mul] at this
  exact this

/-- The final algebra of Lemma 4.6 (the slow robot returns to `q`). -/
theorem final46 {v c dp dq tq dp2 : ℝ} (hv0 : 0 < v) (hv1 : v < 1) (hdp : 0 ≤ dp)
    (hdq : 0 ≤ dq) (htq : 0 ≤ tq) (hvc : 1 < v * c) (hcA : v * (1 - v) * c < 1 + 3 * v)
    (h1 : 2 * (dp + dq) ≤ (dp2 - dp) * (v * c - 1)) (h2 : tq + 2 * (dp2 + dq) ≤ c * dq)
    (h3 : tq + dq + dp ≤ c * dp) (h4 : dq * (1 + 3 * v) < (1 - v) * tq) : False := by
  have hA4 : (v * c - 1) * (1 - v) < 4 * v := by nlinarith
  have hdd : 0 ≤ dp2 - dp := by
    by_contra hneg; push Not at hneg
    have : (dp2 - dp) * (v * c - 1) < 0 := mul_neg_of_neg_of_pos hneg (by linarith)
    linarith
  -- [A]: `2v (dp2 − dp) ≥ (1 − v)(dp + dq)`
  have hA : (1 - v) * (dp + dq) ≤ 2 * v * (dp2 - dp) := by
    have e1 : 2 * (dp + dq) * (1 - v) ≤ (dp2 - dp) * (v * c - 1) * (1 - v) :=
      mul_le_mul_of_nonneg_right h1 (by linarith)
    have e2 : (dp2 - dp) * ((v * c - 1) * (1 - v)) ≤ (dp2 - dp) * (4 * v) :=
      mul_le_mul_of_nonneg_left hA4.le hdd
    nlinarith
  -- [B]: `v(1−v)(tq + 2dp2 + 2dq) ≤ v(1−v) c dq ≤ (1+3v) dq`
  have hvv : 0 < v * (1 - v) := mul_pos hv0 (by linarith)
  have hB : v * (1 - v) * (tq + 2 * dp2 + 2 * dq) ≤ (1 + 3 * v) * dq := by
    have e1 := mul_le_mul_of_nonneg_left h2 hvv.le
    have e2 : v * (1 - v) * (c * dq) ≤ (1 + 3 * v) * dq := by
      have := mul_le_mul_of_nonneg_right hcA.le hdq; nlinarith
    nlinarith
  -- [C]: `v(1−v)(tq + dq) ≤ (1+v)² dp`
  have hC : v * (1 - v) * (tq + dq) ≤ (1 + v) ^ 2 * dp := by
    have e1 : tq + dq ≤ (c - 1) * dp := by linarith
    have e2 := mul_le_mul_of_nonneg_left e1 hvv.le
    have e3 : v * (1 - v) * ((c - 1) * dp) ≤ (1 + v) ^ 2 * dp := by
      have : v * (1 - v) * (c - 1) ≤ (1 + v) ^ 2 := by nlinarith
      have := mul_le_mul_of_nonneg_right this hdp
      nlinarith
    linarith
  -- combine into `(1 − v) tq ≤ (1 + 3v) dq`
  have hcomb : 2 * v * (1 - v) * tq ≤ 2 * v * (1 + 3 * v) * dq := by nlinarith
  have : (1 - v) * tq ≤ (1 + 3 * v) * dq := by
    have h2v : 0 < 2 * v := by linarith
    nlinarith
  linarith

set_option maxHeartbeats 2000000 in
/-- **Lemma 4.6, finite.**  With `T < c`, `vc < τ_w v`, every robot eventually at ratio `≤ M`
with `M < max(v', W*)`, and the slow robot on the frontier at arbitrarily late times: false. -/
theorem lemma46 {c M : ℝ} (hTc : R.T < c) (hcw : R.v * c < wratio R.v) (hvc : 1 < R.v * c)
    (hM : M < max (vp R.v) (WS R.v)) (hevM : ∃ S, ∀ h, S ≤ h → ∀ j, |R.ref j h| ≤ M * h)
    (hfr : ∀ S, ∃ t, S ≤ t ∧ R.Fr t) : False := by
  have hv0 := R.hv0
  have hv1 := R.hv1
  have hvp0 := vp_pos hv0 hv1
  have hvpe := vp_eq hv0 hv1
  have hvvp : R.v ≤ vp R.v := by nlinarith
  have hK1 : R.v * c < 1 + R.v + vp R.v := by
    have := (wratio_le hv0).1; rw [ratioB_eq] at this; linarith
  have hvT := R.vT_gt
  have hT0 : 0 < R.T := by by_contra hT; push Not at hT; nlinarith
  have hT1 : 1 < R.T := by by_contra hT; push Not at hT; nlinarith
  have hc1 : 1 < c := by linarith
  have hvc1 : 0 < R.v * c - 1 := by linarith
  set κ := 2 * R.v / (R.v * c - 1) with hκ
  have hκv : R.v < κ := by
    rw [hκ, lt_div_iff₀ hvc1]; nlinarith
  have hκT : κ < 2 * R.v / (R.v * R.T - 1) := by
    rw [hκ]; apply div_lt_div_of_pos_left (by linarith) (by linarith)
    nlinarith
  obtain ⟨S0, hS0⟩ := hevM
  set B := max S0 1 with hB
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBS : S0 ≤ B := le_max_left _ _
  obtain ⟨t, ht0t, hFr, hmin⟩ := R.exists_min (t0 := R.T * (B + 2)) (by positivity) hκT hfr
  have ht0 : 0 ≤ t := le_trans (by positivity) ht0t
  obtain ⟨σ, hσ, hσt⟩ := R.side_of_fr hFr
  have hσ' := side_neg_of hσ
  have hσσ := side_sq hσ
  -- every side is visited up to `B + 2` by `t`
  have hlarge : ∀ σ', Side σ' → B + 2 ≤ R.ext σ' t := by
    intro σ' hs
    obtain ⟨j, h, hh0, hhT, hj⟩ := R.vis_deadline (y := σ' * (B + 2))
      (by rw [side_abs hs, abs_of_pos (by linarith)]; linarith)
    rw [side_abs hs, abs_of_pos (by linarith)] at hhT
    have := R.le_ext hs j hh0 (hhT.trans ht0t)
    rw [hj, ← mul_assoc, side_sq hs, one_mul] at this
    exact this
  set dp := R.ext σ t with hdp
  set dq := R.ext (-σ) t with hdq
  have hdpB := hlarge σ hσ
  have hdqB := hlarge (-σ) hσ'
  have hr1 : R.ref 1 t = σ * dp := by
    rw [← hσt, ← mul_assoc, hσσ, one_mul]
  have hdpvt : dp ≤ R.v * t := by
    have := R.ref_le_slow ht0
    rw [hr1, side_abs hσ, abs_of_pos (by linarith)] at this
    exact this
  -- (1) the slow robot reaches the far side of `q` in time
  have hq0 : R.v * t + dp + dq ≤ R.v * R.T * dq := by
    have := le_of_small (A := R.v * t + dp + dq) (B := R.v * R.T * dq) (K := R.v * R.T - 1)
      (by linarith) (fun η hη _ => by
        have hy : 1 ≤ |-σ * (dq + η)| := by
          rw [side_abs hσ', abs_of_pos (by linarith)]; linarith
        have hr := R.reach hy ht0 (R.beyond_ext hσ' (show dq < dq + η by linarith))
        rw [hr1, side_abs hσ', abs_of_pos (show (0:ℝ) < dq + η by linarith),
          show -σ * (dq + η) - σ * dp = -σ * (dp + dq + η) by ring, side_abs hσ',
          abs_of_pos (show (0:ℝ) < dp + dq + η by linarith)] at hr
        have := mul_le_mul_of_nonneg_left hr hv0.le
        have e : R.v * (t + (dp + dq + η) / R.v) = R.v * t + (dp + dq + η) := by field_simp
        nlinarith)
    exact this
  have hq1 : R.v * t + dp < (R.v * c - 1) * dq := by nlinarith
  have hq2 : vp R.v * dp < R.v * dq := by
    have e1 : 2 * dp < (R.v * c - 1) * dq := by linarith
    have e2 : vp R.v * (R.v * c - 1) < 2 * R.v := by nlinarith
    nlinarith
  -- (2) a visit of `q` after `t` needs the far side of `p` visited
  set δ := t - (R.T * dp - dp - dq) with hδ
  have hδ0 : 0 < δ := by
    have e1 : R.v * (R.T * dp) < R.v * (c * dp) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hTc (by linarith)) hv0
    have e2 : (R.v * c - R.v - vp R.v) * dp < 1 * dp :=
      mul_lt_mul_of_pos_right (by linarith) (by linarith)
    have e3 : R.v * (R.T * dp - dp - dq) < R.v * t := by
      have e4 : R.v * (R.T * dp - dp - dq) = R.v * (R.T * dp) - R.v * dp - R.v * dq := by ring
      have e5 : R.v * (c * dp) - R.v * dp - vp R.v * dp = (R.v * c - R.v - vp R.v) * dp := by
        ring
      linarith
    have := lt_of_mul_lt_mul_left e3 hv0.le
    rw [hδ]; linarith
  set ζ := δ / R.T with hζ
  have hζ0 : 0 < ζ := div_pos hδ0 hT0
  have hζT : R.T * ζ = δ := by rw [hζ]; field_simp
  have hpush : ∀ t', t ≤ t' → ∀ j, R.ref j t' = -σ * dq → dp + ζ ≤ R.ext σ t' := by
    intro t' htt' j hj
    by_contra hlt
    push Not at hlt
    have hy : 1 ≤ |σ * (dp + ζ)| := by rw [side_abs hσ, abs_of_pos (by linarith)]; linarith
    have hr := R.reach_any hy (ht0.trans htt') (R.beyond_ext hσ hlt) j
    rw [hj, side_abs hσ, abs_of_pos (show (0:ℝ) < dp + ζ by linarith),
      show σ * (dp + ζ) - -σ * dq = σ * (dp + ζ + dq) by ring, side_abs hσ,
      abs_of_pos (show (0:ℝ) < dp + ζ + dq by linarith)] at hr
    nlinarith
  -- (3) the first visit of `q`, by the fast robot, at ratio between `v'` and `W*`
  have hvisq : R.Vis (-σ * dq) t := R.below_ext hσ' ht0 (by linarith) le_rfl
  have hyq : 1 ≤ |-σ * dq| := by rw [side_abs hσ', abs_of_pos (by linarith)]; linarith
  obtain ⟨tq, htq0, -, ⟨jq, hjq⟩, hminq⟩ := R.first_visit hyq
  have htqt : tq ≤ t := by
    obtain ⟨j, h, hh0, hht, hj⟩ := hvisq
    by_contra hlt; push Not at hlt
    exact hminq j h hh0 (by linarith) hj
  have hdqtq : dq ≤ tq := by
    have := R.ref_le jq htq0; rw [hjq, side_abs hσ', abs_of_pos (by linarith)] at this
    exact this
  have hpq : tq + dp + dq ≤ R.T * dp := by
    have := le_of_small (A := tq + dp + dq) (B := R.T * dp) (K := R.T - 1) (by linarith)
      (fun η hη _ => by
        have hy : 1 ≤ |σ * (dp + η)| := by rw [side_abs hσ, abs_of_pos (by linarith)]; linarith
        have hnv : ¬ R.Vis (σ * (dp + η)) tq :=
          R.beyond_ext hσ (lt_of_le_of_lt (R.ext_mono hσ htq0 htqt) (by linarith))
        have hr := R.reach_any hy htq0 hnv jq
        rw [hjq, side_abs hσ, abs_of_pos (show (0:ℝ) < dp + η by linarith),
          show σ * (dp + η) - -σ * dq = σ * (dp + η + dq) by ring, side_abs hσ,
          abs_of_pos (show (0:ℝ) < dp + η + dq by linarith)] at hr
        nlinarith)
    exact this
  have hvptq : vp R.v * tq < dq := by
    have e1 : vp R.v * tq ≤ vp R.v * ((R.T - 1) * dp - dq) :=
      mul_le_mul_of_nonneg_left (by linarith) hvp0.le
    have e2 : vp R.v * ((R.T - 1) * dp) ≤ vp R.v * ((c - 1) * dp) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
        hvp0.le
    have e3 : (c - 1) * (vp R.v * dp) < (c - 1) * (R.v * dq) :=
      mul_lt_mul_of_pos_left hq2 (by linarith)
    nlinarith
  have hjq0 : jq = 0 := by
    rcases Fin.exists_fin_two.mp ⟨jq, rfl⟩ with h | h
    · exact h
    · exfalso
      subst h
      have := R.ref_le_slow htq0
      rw [hjq, side_abs hσ', abs_of_pos (by linarith)] at this
      nlinarith
  subst hjq0
  have hdqM : dq ≤ M * tq := by
    have := hS0 tq (by linarith) 0
    rw [hjq, side_abs hσ', abs_of_pos (by linarith)] at this
    exact this
  have htq_pos : 0 < tq := by linarith
  have hMvp : vp R.v < M := by
    by_contra hle; push Not at hle
    have := mul_le_mul_of_nonneg_right hle htq_pos.le
    linarith
  have hMW : M < WS R.v := by
    rcases lt_max_iff.mp hM with h | h
    · linarith
    · exact h
  have hdqW : dq < WS R.v * tq := lt_of_le_of_lt hdqM (mul_lt_mul_of_pos_right hMW htq_pos)
  have hv1' : R.v < 1 := by
    by_contra hge; push Not at hge
    have : WS R.v ≤ 0 := by unfold WS; apply div_nonpos_of_nonpos_of_nonneg <;> linarith
    linarith
  have hcA : R.v * (1 - R.v) * c < 1 + 3 * R.v := by
    have := lt_of_lt_of_le hcw ((wratio_le hv0).2 hv1')
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  have hK4 : (R.v * c - 1) * (1 - R.v) < 4 * R.v := by nlinarith
  have hcW : R.v * c * WS R.v < 1 := by
    unfold WS
    rw [mul_div_assoc', div_lt_one (by linarith)]
    nlinarith
  -- (4) no frontier time of the slow robot after `t` while `q` keeps its extent
  have hnoFr : ∀ t', t < t' → R.ext (-σ) t' ≤ dq → σ * R.ref 1 t' ≠ R.ext σ t' := by
    intro t' htt' hext heq
    have hFr' := R.fr_of_side hσ heq
    have hle := hmin t' (by linarith) hFr'
    rw [R.Δ_side hσ, R.Δ_side hσ] at hle
    have hsl := R.ref_slow ht0 htt'.le
    have h1 : σ * R.ref 1 t' - σ * R.ref 1 t ≤ |R.ref 1 t' - R.ref 1 t| := by
      rw [← mul_sub, ← side_abs hσ (R.ref 1 t' - R.ref 1 t)]; exact le_abs_self _
    have h2 : σ * R.ref 1 t = dp := hσt
    have : (κ - R.v) * (t' - t) ≤ 0 := by nlinarith
    have : 0 < (κ - R.v) * (t' - t) := mul_pos (by linarith) (by linarith)
    linarith
  -- (5) the first return to `q` after `t`
  set H := R.T * (dq + 1) with hH
  obtain ⟨jv, hv, hhv0, hhvH, hjv⟩ := R.vis_deadline (y := -σ * (dq + 1))
    (by rw [side_abs hσ', abs_of_pos (by linarith)]; linarith)
  rw [side_abs hσ', abs_of_pos (by linarith)] at hhvH
  have hvt : t < hv := by
    by_contra hle; push Not at hle
    have := R.le_ext hσ' jv hhv0 hle
    rw [hjv, ← mul_assoc, side_sq hσ', one_mul] at this
    linarith
  set Q := {x ∈ Set.Icc t H | ∃ j, R.ref j x = -σ * dq} with hQ
  have hQne : Q.Nonempty := by
    have hc : ContinuousOn (fun x => -σ * R.ref jv x) (Set.Icc t hv) :=
      continuousOn_const.mul ((R.ref_cont jv hv).mono (Set.Icc_subset_Icc_left ht0))
    have hjt := R.le_ext hσ' jv ht0 le_rfl
    obtain ⟨h, hh, hjh⟩ := intermediate_value_Icc hvt.le hc
      (show dq ∈ Set.Icc (-σ * R.ref jv t) (-σ * R.ref jv hv) by
        rw [hjv, ← mul_assoc, side_sq hσ', one_mul]; constructor <;> linarith)
    refine ⟨h, ⟨hh.1, hh.2.trans hhvH⟩, jv, ?_⟩
    have := congrArg (fun x => -σ * x) hjh
    simp only at this
    rw [← mul_assoc, side_sq hσ', one_mul] at this
    exact this
  have hQc : IsClosed Q := by
    have e : Q = (Set.Icc t H ∩ (R.ref 0) ⁻¹' {-σ * dq}) ∪ (Set.Icc t H ∩ (R.ref 1) ⁻¹' {-σ * dq}) := by
      ext x
      simp only [hQ, Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff]
      constructor
      · rintro ⟨hx, j, hj⟩
        rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with h | h <;> subst h
        · exact Or.inl ⟨hx, hj⟩
        · exact Or.inr ⟨hx, hj⟩
      · rintro (⟨hx, hj⟩ | ⟨hx, hj⟩)
        · exact ⟨hx, 0, hj⟩
        · exact ⟨hx, 1, hj⟩
    rw [e]
    exact (((R.ref_cont 0 H).mono (Set.Icc_subset_Icc_left ht0)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton).union
      (((R.ref_cont 1 H).mono (Set.Icc_subset_Icc_left ht0)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton)
  have hQk : IsCompact Q := isCompact_Icc.of_isClosed_subset hQc (fun x hx => hx.1)
  set t2 := sInf Q with ht2
  have ht2Q : t2 ∈ Q := hQk.sInf_mem hQne
  have ht2min : ∀ x ∈ Q, t2 ≤ x := fun x hx => csInf_le hQk.bddBelow hx
  obtain ⟨⟨htt2, ht2H⟩, j2, hj2⟩ := ht2Q
  have ht2t : t < t2 := by
    rcases lt_or_eq_of_le htt2 with h | h
    · exact h
    · exfalso
      have := hpush t le_rfl j2 (by rw [h]; exact hj2)
      linarith
  have hno2 : ∀ h, t ≤ h → h < t2 → ∀ j, R.ref j h ≠ (-σ) * dq := by
    intro h hth hh j hj
    have := ht2min h ⟨⟨hth, by linarith⟩, j, hj⟩
    linarith
  have hext2 : R.ext (-σ) t2 ≤ dq := R.no_cross hσ' ht0 htt2 le_rfl hno2
  have hext2' : R.ext (-σ) t2 = dq := le_antisymm hext2 (R.ext_mono hσ' ht0 htt2)
  set dp2 := R.ext σ t2 with hdp2
  have hdp2ζ : dp + ζ ≤ dp2 := hpush t2 htt2 j2 hj2
  -- the first visitor of the far point `σ dp2` is the fast robot
  have hyP : 1 ≤ |σ * dp2| := by rw [side_abs hσ, abs_of_pos (by linarith)]; linarith
  obtain ⟨hP, hP0, -, ⟨jP, hjP⟩, hPmin⟩ := R.first_visit hyP
  have hvisP : R.Vis (σ * dp2) t2 := R.below_ext hσ (ht0.trans htt2) (by linarith) le_rfl
  have hPt2 : hP ≤ t2 := by
    obtain ⟨j, h, hh0, hht, hj⟩ := hvisP
    by_contra hlt; push Not at hlt
    exact hPmin j h hh0 (by linarith) hj
  have hPt : t < hP := by
    by_contra hle; push Not at hle
    have := R.le_ext hσ jP hP0 hle
    rw [hjP, ← mul_assoc, hσσ, one_mul] at this
    linarith
  have hextP : R.ext σ hP = dp2 := by
    apply le_antisymm (R.ext_mono hσ hP0 hPt2)
    have := R.le_ext hσ jP hP0 le_rfl
    rw [hjP, ← mul_assoc, hσσ, one_mul] at this
    exact this
  have hjP0 : jP = 0 := by
    rcases Fin.exists_fin_two.mp ⟨jP, rfl⟩ with h | h
    · exact h
    · exfalso
      subst h
      apply hnoFr hP hPt ((R.ext_mono hσ' hP0 hPt2).trans hext2)
      rw [hjP, ← mul_assoc, hσσ, one_mul, hextP]
  subst hjP0
  have hdist : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → |σ * a - -σ * b| = a + b := by
    intro a b ha hb
    rw [show σ * a - -σ * b = σ * (a + b) by ring, side_abs hσ, abs_of_nonneg (by linarith)]
  have htravP : dp2 + dq ≤ hP - tq := by
    have := R.ref_lip 0 htq0 (htqt.trans hPt.le)
    rw [hjP, hjq, hdist dp2 dq (by linarith) (by linarith)] at this
    exact this
  -- `q`'s far side has its deadline: at `hP` (and later) it is still unvisited
  have hqfar : ∀ x, hP ≤ x → x ≤ t2 → ∀ j, x + |-σ * dq - R.ref j x| ≤ R.T * dq := by
    intro x hx hxt j
    have hx0 : 0 ≤ x := hP0.trans hx
    exact le_of_small (A := x + |-σ * dq - R.ref j x|) (B := R.T * dq) (K := R.T + 1)
      (by linarith) (fun η hη _ => by
        have hy : 1 ≤ |-σ * (dq + η)| := by
          rw [side_abs hσ', abs_of_pos (by linarith)]; linarith
        have hnv : ¬ R.Vis (-σ * (dq + η)) x :=
          R.beyond_ext hσ' (lt_of_le_of_lt ((R.ext_mono hσ' hx0 hxt).trans hext2) (by linarith))
        have hr := R.reach_any hy hx0 hnv j
        rw [side_abs hσ', abs_of_pos (show (0:ℝ) < dq + η by linarith)] at hr
        have htri : |-σ * dq - R.ref j x| ≤ |-σ * (dq + η) - R.ref j x| + η := by
          have := abs_sub_le (-σ * dq) (-σ * (dq + η)) (R.ref j x)
          rw [show -σ * dq - -σ * (dq + η) = -σ * (-η) by ring, side_abs hσ', abs_neg,
            abs_of_pos hη] at this
          linarith
        nlinarith)
  rcases Fin.exists_fin_two.mp ⟨j2, rfl⟩ with hj | hj <;> subst hj
  · -- case A: the fast robot returns to `q`
    have htrav2 : dq + dp2 ≤ t2 - hP := by
      have := R.ref_lip 0 hP0 hPt2
      rw [hj2, hjP, show -σ * dq - σ * dp2 = -σ * (dq + dp2) by ring, side_abs hσ',
        abs_of_nonneg (by linarith)] at this
      exact this
    have h38 : 2 * R.v * t2 + (dp2 + dq) ≤ R.v * R.T * (dp2 + dq) := by
      exact le_of_small (A := 2 * R.v * t2 + (dp2 + dq)) (B := R.v * R.T * (dp2 + dq))
        (K := 2 * R.v * R.T) (by positivity) (fun η hη _ => by
          have hr := R.reach2 (σ := σ) (t := t2) (a := dp2 + η) (b := dq + η) hσ
            (ht0.trans htt2) (by linarith) (by linarith)
            (R.beyond_ext hσ (by linarith)) (R.beyond_ext hσ' (by linarith))
          have h1 := mul_le_mul_of_nonneg_left hr hv0.le
          have e : R.v * (2 * t2 + (dp2 + η + (dq + η)) / R.v) =
              2 * R.v * t2 + (dp2 + dq + 2 * η) := by field_simp; ring
          rw [e] at h1
          have hT2 : R.v * (R.T * (dp2 + η + (dq + η))) =
              R.v * R.T * (dp2 + dq) + 2 * R.v * R.T * η := by ring
          linarith only [h1, hη, hT2])
    have hqd := hqfar t2 hPt2 le_rfl 0
    rw [hj2, sub_self, abs_zero, add_zero] at hqd
    have ht2pos : 0 < t2 := by linarith
    have hvt2 : R.v * t2 < tq := by
      have e1 : R.v * t2 ≤ R.v * (R.T * dq) := mul_le_mul_of_nonneg_left hqd hv0.le
      have e2 : R.v * (R.T * dq) < R.v * (c * dq) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hTc (by linarith)) hv0
      have e3 : R.v * c * dq < R.v * c * (WS R.v * tq) :=
        mul_lt_mul_of_pos_left hdqW (by positivity)
      have e4 : R.v * c * WS R.v * tq < 1 * tq := mul_lt_mul_of_pos_right hcW htq_pos
      linarith only [e1, e2, e3, e4]
    have hsum : 2 * (dp2 + dq) ≤ t2 - tq := by linarith only [htrav2, htravP]
    have hs0 : 0 ≤ dp2 + dq := by linarith only [hdp2ζ, hζ0, hdpB, hdqB, hB1]
    have e5 : (R.v * R.T - 1) * (dp2 + dq) ≤ (R.v * c - 1) * (dp2 + dq) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hs0
    have e5' : 2 * R.v * t2 ≤ (R.v * R.T - 1) * (dp2 + dq) := by linarith only [h38]
    have e6 : (R.v * c - 1) * (2 * (dp2 + dq)) ≤ (R.v * c - 1) * (t2 - tq) :=
      mul_le_mul_of_nonneg_left hsum hvc1.le
    have e7 : (R.v * c - 1) * (t2 - tq) < (R.v * c - 1) * (t2 - R.v * t2) :=
      mul_lt_mul_of_pos_left (by linarith only [hvt2]) hvc1
    have e8 : (R.v * c - 1) * (1 - R.v) * t2 < 4 * R.v * t2 := mul_lt_mul_of_pos_right hK4 ht2pos
    linarith only [e5, e5', e6, e7, e8]
  · -- case B: the slow robot returns to `q`
    have hFr2 : R.Fr t2 := R.fr_of_side hσ' (by rw [hj2, ← mul_assoc, side_sq hσ', one_mul,
      hext2'])
    have hle := hmin t2 (by linarith) hFr2
    rw [R.Δ_side hσ, R.Δ_side hσ, hext2'] at hle
    have htrav1 : dp + dq ≤ R.v * (t2 - t) := by
      have := R.ref_slow ht0 htt2
      rw [hj2, hr1, show -σ * dq - σ * dp = -σ * (dp + dq) by ring, side_abs hσ',
        abs_of_nonneg (by linarith)] at this
      exact this
    have h1 : 2 * (dp + dq) ≤ (dp2 - dp) * (R.v * c - 1) := by
      have e1 : κ * (t2 - t) ≤ dp2 - dp := by linarith only [hle]
      have e2 : κ * (t2 - t) * (R.v * c - 1) ≤ (dp2 - dp) * (R.v * c - 1) :=
        mul_le_mul_of_nonneg_right e1 hvc1.le
      have e3 : κ * (t2 - t) * (R.v * c - 1) = 2 * R.v * (t2 - t) := by
        rw [hκ]; field_simp
      linarith only [e2, e3, htrav1]
    have hdq0 : 0 ≤ dq := by linarith only [hdqB, hB1]
    have hdp0 : 0 ≤ dp := by linarith only [hdpB, hB1]
    have h2 : tq + 2 * (dp2 + dq) ≤ c * dq := by
      have hq := hqfar hP le_rfl hPt2 0
      rw [hjP, show -σ * dq - σ * dp2 = -σ * (dq + dp2) by ring, side_abs hσ',
        abs_of_nonneg (by linarith)] at hq
      have e := mul_le_mul_of_nonneg_right hTc.le hdq0
      linarith only [hq, htravP, e]
    have h3 : tq + dq + dp ≤ c * dp := by
      have e := mul_le_mul_of_nonneg_right hTc.le hdp0
      linarith only [hpq, e]
    have h4 : dq * (1 + 3 * R.v) < (1 - R.v) * tq := by
      have := hdqW; unfold WS at this
      rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)] at this
      linarith
    exact final46 hv0 hv1' (by linarith) (by linarith) htq0 hvc hcA h1 h2 h3 h4

/-! ## W5. The bound -/

/-- If the fast robot does not lead, the slow robot is on the frontier at arbitrarily late
times (it is the first visitor of far points). -/
theorem fr_of_not_lead (h : ¬ ∃ D0, R.Lead D0) : ∀ S, ∃ t, S ≤ t ∧ R.Fr t := by
  intro S
  unfold Lead at h
  push Not at h
  obtain ⟨y, hy, hh, hh0, hry, hno⟩ := h (max S 1)
  have hy1 : 1 ≤ |y| := (le_max_right _ _).trans hy
  obtain ⟨ty, hty0, -, ⟨j, hj⟩, hmin⟩ := R.first_visit hy1
  have htyh : ty ≤ hh := by
    by_contra hlt; push Not at hlt
    exact hmin 1 hh hh0 hlt hry
  have hj1 : j = 1 := by
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with h' | h'
    · subst h'; exact absurd hj (hno ty hty0 htyh)
    · exact h'
  subst hj1
  have hy0 : y ≠ 0 := by intro h0; rw [h0, abs_zero] at hy1; linarith
  set σ : ℝ := if 0 < y then 1 else -1 with hσdef
  have hσ : Side σ := by rw [hσdef]; split_ifs; exact side_one; exact side_neg
  have hσy : σ * y = |y| := by
    rw [hσdef]; split_ifs with hpos
    · rw [one_mul, abs_of_pos hpos]
    · rw [abs_of_neg (lt_of_le_of_ne (not_lt.mp hpos) hy0)]; ring
  have hext : R.ext σ ty = |y| := by
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      obtain ⟨j', h', hh'0, hh'ty, hj'⟩ := R.ext_attained hσ hty0
      have hc : ContinuousOn (fun x => σ * R.ref j' x) (Set.Icc 0 h') :=
        continuousOn_const.mul (R.ref_cont j' h')
      obtain ⟨h'', hh'', hj''⟩ := intermediate_value_Icc hh'0 hc
        (show |y| ∈ Set.Icc (σ * R.ref j' 0) (σ * R.ref j' h') by
          rw [R.ref_zero, mul_zero]; constructor <;> linarith [abs_nonneg y])
      have hlt : h'' < h' := by
        rcases lt_or_eq_of_le hh''.2 with h1 | h1
        · exact h1
        · simp only at hj''; rw [h1] at hj''; linarith
      apply hmin j' h'' hh''.1 (lt_of_lt_of_le hlt hh'ty)
      have := congrArg (fun x => σ * x) hj''
      simp only at this
      rw [← mul_assoc, side_sq hσ, one_mul, ← hσy, ← mul_assoc, side_sq hσ, one_mul] at this
      exact this
    · have := R.le_ext hσ 1 hty0 le_rfl
      rw [hj, hσy] at this
      exact this
  refine ⟨ty, ?_, R.fr_of_side hσ (by rw [hj, hσy, hext])⟩
  have := R.ref_le 1 hty0
  rw [hj] at this
  linarith [le_max_left S 1]

/-- **The lower bound of Theorem 4.8**: every wireless solver has `v T ≥ τ_w`, the ratio of `A*`
for `v ≤ √17 − 4` and of `B*` above. -/
theorem wratio_le_vT : wratio R.v ≤ R.v * R.T := by
  by_contra h
  push Not at h
  have hv0 := R.hv0
  set c := (R.T + wratio R.v / R.v) / 2 with hc
  have hTc : R.T < c := by
    rw [hc]; have : R.T < wratio R.v / R.v := by rw [lt_div_iff₀ hv0]; linarith
    linarith
  have hcw : R.v * c < wratio R.v := by
    have : c < wratio R.v / R.v := by
      rw [hc]; have : R.T < wratio R.v / R.v := by rw [lt_div_iff₀ hv0]; linarith
      linarith
    rwa [lt_div_iff₀ hv0, mul_comm] at this
  have hvc : 1 < R.v * c := by
    have := R.vT_gt
    have : R.v * R.T < R.v * c := mul_lt_mul_of_pos_left hTc hv0
    linarith
  by_cases hL : ∃ D0, R.Lead D0
  · obtain ⟨D0, hL⟩ := hL
    exact R.w_case_ii hTc hcw hvc hL
  · have hfr := R.fr_of_not_lead hL
    have hW := R.w_bound hTc hcw
    set W := max (R.prog 0) (R.prog 1) with hWdef
    set ε := (max (vp R.v) (WS R.v) - W) / 2 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨S, hS⟩ := R.both_eventually hε0
    exact R.lemma46 hTc hcw hvc (M := W + ε) (by rw [hε]; linarith) ⟨S, hS⟩ hfr

end BRuns

/-! ## W6. The wireless model and the rows -/

namespace WirelessRows

open MobilityMatters.Survey.Evacuation
open MobilityMatters.Survey.LinearSearch.TwoSpeedsLower
open MobilityMatters.Survey.LinearSearch.TwoSpeedsLowerRows (profile_facts)

local notation "E" => EuclideanSpace ℝ (Fin 2)

/-- **The runs of a wireless two-speed strategy** as `BRuns`. -/
noncomputable def ofStratW (alg : SearchStrategy)
    (hadm : Compose.Admissible Models.parts_line_two_speeds_wireless alg) (hk : alg.k = 2)
    (sp : ℕ → ℝ)
    (hsp : Models.parts_line_two_speeds_wireless.speeds.profile
      (Models.parts_line_two_speeds_wireless.domain.speedRange
        Models.parts_line_two_speeds_wireless.goal.everyRobot) sp) (B : ℝ)
    (hsol : ∀ x, 1 ≤ |x| → ∀ i, ∃ t, 0 ≤ t ∧ t ≤ B * |x| ∧
      alg.γ (lineInstSp alg.k sp x) alg.coins i t = !₂[x, 0]) : BRuns :=
  let P := Models.parts_line_two_speeds_wireless
  have hwf : ∀ x, 1 ≤ |x| → Compose.WellFormed P (lineInstSp alg.k sp x) := fun x hx =>
    lineInstSp_wf P rfl rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) alg.k hadm.1 sp hsp x hx
  { γ := fun x i => alg.γ (lineInstSp alg.k sp x) alg.coins (finCongr hk.symm i)
    T := B
    v := sp 1
    hv0 := (profile_facts (P := P) rfl rfl hsp).2.1
    hv1 := (profile_facts (P := P) rfl rfl hsp).2.2
    start := fun x hx i => hadm.2.1 _ (hwf x hx) alg.coins _
    speed := fun x hx i => by
      have h := hadm.2.2.1 _ (hwf x hx)
      obtain ⟨h0, -, hv1⟩ := profile_facts (P := P) rfl rfl hsp
      have hle : sp (finCongr hk.symm i).val ≤ 1 := by
        have : (finCongr hk.symm i).val = i.val := rfl
        rw [this]
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with hi | hi <;> subst hi
        · show sp 0 ≤ 1; rw [h0]
        · exact hv1
      intro s t hs hst
      have := h.2 (finCongr hk.symm i) s t hs hst
      change dist _ _ ≤ sp (finCongr hk.symm i).val * (t - s) at this
      have hd := dist_nonneg (x := alg.γ (lineInstSp alg.k sp x) alg.coins (finCongr hk.symm i) s)
        (y := alg.γ (lineInstSp alg.k sp x) alg.coins (finCongr hk.symm i) t)
      nlinarith
    slow := fun x hx => (hadm.2.2.1 _ (hwf x hx)).2 (finCongr hk.symm 1)
    line := fun x hx i t ht => by
      have h := hadm.2.2.2.1 _ (hwf x hx) alg.coins (finCongr hk.symm i) t ht
      have hdom : (lineInstSp alg.k sp x).domain = lineAxis := rfl
      rw [hdom] at h
      exact h
    wcausal := fun x y hx hy => by
      intro i s hs hne
      have h := hadm.2.2.2.2.1 _ _ (hwf x hx) (hwf y hy)
      have h' : CommOk Communication.wireless alg (lineInstSp alg.k sp x)
          (lineInstSp alg.k sp y) := h
      obtain ⟨j, u, hu0, hus, ⟨-, s', hs'0, hs'u, hf⟩ | ⟨-, s', hs'0, hs'u, hf⟩⟩ :=
        h' (lineInstSp_shape alg.k sp x y) alg.coins (finCongr hk.symm i) s hne
      · refine ⟨(finCongr hk.symm).symm j, s', hs'0, hs'u.trans hus, Or.inl ?_⟩
        simp only [Equiv.apply_symm_apply]
        exact hf
      · refine ⟨(finCongr hk.symm).symm j, s', hs'0, hs'u.trans hus, Or.inr ?_⟩
        simp only [Equiv.apply_symm_apply]
        exact hf
    solve := fun x hx i => hsol x hx _ }

/-- **Every wireless solver claims at least the ratio of Theorem 4.8 at every instance.** -/
theorem bound_w (A : Models.model_line_two_speeds_wireless.Algo)
    (hsol : ∀ w, Models.model_line_two_speeds_wireless.admits A w →
      Models.model_line_two_speeds_wireless.Solves A w)
    (w₀ : Models.model_line_two_speeds_wireless.World) :
    wratio (w₀.1.speeds 1) ≤ Models.model_line_two_speeds_wireless.cost A w₀ := by
  have hsp := Compose.WellFormed.speedProfile w₀.2
  obtain ⟨h0, hv0, hv1⟩ := profile_facts (P := Models.parts_line_two_speeds_wireless) rfl rfl hsp
  have hk : A.1.k = 2 := A.2.1
  have hmin : min (w₀.1.speeds 0) (w₀.1.speeds 1) = w₀.1.speeds 1 := by
    rw [h0]; exact min_eq_right hv1
  have hcost : Models.model_line_two_speeds_wireless.cost A w₀ = A.1.speedBound w₀.1.speeds := by
    change A.1.dist.expect (fun _ => A.1.speedBound w₀.1.speeds) = _
    exact SearchDistribution.expect_const _ _
  let R := ofStratW A.1 A.2 hk w₀.1.speeds hsp (A.1.speedBound w₀.1.speeds / w₀.1.speeds 1)
    (fun x hx i => by
      have hw := lineInstSp_wf Models.parts_line_two_speeds_wireless rfl rfl rfl (fun _ => by first | trivial | exact fun h => nomatch h) (fun k (hk : Problems.RobotsTwo k) => by rw [show k = 2 from hk]; norm_num) A.1.k
        A.2.1 w₀.1.speeds hsp x hx
      obtain ⟨t, ht0, htT, e, he, ht⟩ := hsol ⟨lineInstSp A.1.k w₀.1.speeds x, hw⟩ rfl i
        (by simp [lineInstSp, Compose.instanceOf])
      have he' : e = !₂[x, 0] := Finset.mem_singleton.mp he
      refine ⟨t, ht0, ?_, ht.trans he'⟩
      have e1 : t ≤ A.1.speedBound w₀.1.speeds *
          dist (lineInstSp A.1.k w₀.1.speeds x).start (lineInstSp A.1.k w₀.1.speeds x).hidden /
          min (w₀.1.speeds 0) (w₀.1.speeds 1) := htT
      rwa [hmin, lineInstSp_dist, mul_div_right_comm] at e1)
  have h := R.wratio_le_vT
  have hRv : R.v = w₀.1.speeds 1 := rfl
  have hRT : R.v * R.T = A.1.speedBound w₀.1.speeds := by
    change w₀.1.speeds 1 * (A.1.speedBound w₀.1.speeds / w₀.1.speeds 1) = _
    field_simp
  rw [hcost, ← hRT, ← hRv]
  exact h

/-- **Row `lb_Bampas2019Speeds_line_two_speeds_wireless_0`** ([Bampas2019Speeds] Theorem 4.8),
exactly as generated. -/
theorem lb_wireless :
    Claims.evacuation.obligation_lb_Bampas2019Speeds_line_two_speeds_wireless_0
      Models.model_line_two_speeds_wireless Models.model_line_two_speeds_wireless_assumptions := by
  intro alg hsol w₀ hw₀ _ ε hε
  refine ⟨w₀, hw₀, rfl, ?_⟩
  have := bound_w alg hsol w₀
  unfold wratio ratioB at this
  show (if w₀.1.speeds 1 ≤ Real.sqrt (17 : ℝ) - (4 : ℝ) then
      ((1 : ℝ) + ((3 : ℝ) * w₀.1.speeds 1)) / ((1 : ℝ) - w₀.1.speeds 1)
    else (((2 : ℝ) + w₀.1.speeds 1) + Real.sqrt ((w₀.1.speeds 1 ^ 2) +
      ((8 : ℝ) * w₀.1.speeds 1))) / (2 : ℝ)) - ε ≤ _
  linarith

/-- The row with a solver in the same model (`A*` / `B*`). -/
theorem obligation_lb_Bampas2019Speeds_line_two_speeds_wireless_0_nonvacuous :
    Claims.evacuation.obligation_lb_Bampas2019Speeds_line_two_speeds_wireless_0
        Models.model_line_two_speeds_wireless Models.model_line_two_speeds_wireless_assumptions ∧
      ∃ u : Models.model_line_two_speeds_wireless.Algo, ∀ w,
        Models.model_line_two_speeds_wireless.admits u w →
          Models.model_line_two_speeds_wireless.Solves u w :=
  ⟨lb_wireless, TwoSpeedsWireless.wAlgo, fun w _ => TwoSpeedsWireless.w_solves w⟩

/-- **Row `optimal_time_line_two_speeds_wireless`** — `A*`/`B*` and the lower bound. -/
theorem obligation_optimal_time_line_two_speeds_wireless :
    Claims.evacuation.obligation_optimal_time_line_two_speeds_wireless
      Models.model_line_two_speeds_wireless Models.model_line_two_speeds_wireless_assumptions :=
  ⟨TwoSpeedsWireless.obligation_Bampas2019Speeds_line_two_speeds_wireless_0, lb_wireless⟩

end WirelessRows

end MobilityMatters.Survey.LinearSearch.TwoSpeedsChain

#print axioms MobilityMatters.Survey.LinearSearch.TwoSpeedsChain.WirelessRows.obligation_lb_Bampas2019Speeds_line_two_speeds_wireless_0_nonvacuous
#print axioms MobilityMatters.Survey.LinearSearch.TwoSpeedsChain.WirelessRows.obligation_optimal_time_line_two_speeds_wireless
