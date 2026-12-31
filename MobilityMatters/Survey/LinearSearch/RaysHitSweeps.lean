module

public import MobilityMatters.Techniques.Search.Star
public import MobilityMatters.Techniques.Trajectories.Hits
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-!
# From hit times on `w` rays to sweeps (piece B of hub task #952)

Source: [Ma2026Cyclic], Sec. 2.1 (p. 2): a deterministic search is a sequence of sweeps
`(P t, l t)`, each from the centre out to `l t` and back, and by eq. (1) (p. 2) every sweep
covers new ground, `F t (P t) < l t`.  The paper **assumes** this form.  Here it is derived from
the first hit times `h i D` (ray `i`, distance `D > 1`) of a robot of speed `1`.  The cost of a sweep
sequence under the uniform ray and the density `ε x^(-(1+ε))`, `x ≥ 1`, is eq. (2)-(9) (pp. 2-3):
`1 + (2 ε / (w (1+ε))) K`, `K = ∑ t, l t * ∑ i, F (t+1) i ^ (-(1+ε))`.

## The proof

* **One sweep** (`next_sweep`).  The state is a frontier vector `F ≥ 1` and a time `C` with
  `C + D ≤ h i D` for all `D > F i`.  Let `i` be the ray on which new ground is found first, and `m`
  the infimum of the times of new ground on the other rays.  The sweep goes to the **supremum** `l`
  of the new distances of ray `i` reached before `m`.  The state `(update F i l, C + 2 l)`
  satisfies the invariant again.  No loss `d > 0` is needed when the supremum is not attained.
* **All sweeps** (`exists_sweeps`).  Since `l t ≥ 1`, the time of sweep `t` is at least `2 t`; so a
  frontier that stayed bounded would contradict that `h i D` is finite.  Movements that find nothing
  new, and movements below distance `1`, never appear in the state.
* **The integral** (`hits_to_sweeps`).  `D + ∑ 2 l t ≤ h i D`, the sum over the sweeps `t` with
  `F (t+1) i < D` (`waste_le`); integrate over `D > 1` and exchange sum and integral.

## Differences from the wording of the brief

* `2 ≤ w` is a hypothesis, as in the source ("Throughout, w ≥ 2", p. 2): on one ray no other ray ends a
  sweep.
* The sweeps satisfy the inequality exactly (no loss `d`).
* The condition `h i D + (D' - D) ≤ h i D'` is not needed for the sweeps, so it is not a hypothesis
  of `hits_to_sweeps`; it is proved for paths in `path_hitTimes`.

## Status

| Source | Lean name | Status |
|---|---|---|
| (glue) the next sweep | `next_sweep` | PROVED; hypotheses `2 ≤ w`, the rule for two rays `hopp`, `1 ≤ F`, the invariant `hinv` |
| [Ma2026Cyclic] Sec. 2.1 and eq. (1), p. 2: a search is a sequence of sweeps that cover new ground | `exists_sweeps` | PROVED; hypotheses `2 ≤ w`, `D ≤ h i D` (`hge`), the rule for two rays `hopp` |
| (glue) the unsuccessful round trips before `D` is hit | `waste_le` | PROVED; hypotheses `hge`, `0 ≤ l t`, and the time bound `htime` that `exists_sweeps` proves |
| (glue) `∫_{x > c} A x^a` | `lintegral_const_rpow` | PROVED; hypotheses `0 ≤ A`, `a < -1`, `0 < c` |
| [Ma2026Cyclic] eq. (2)-(9), pp. 2-3, as a lower bound (`≥`) for arbitrary hit times | `hits_to_sweeps` | PROVED; hypotheses `2 ≤ w`, `0 < ε`, `hge`, `hopp` |
| (glue) a point of the star with the separating value of `(i, D)` is that point | `eq_rayPoint_of_sep` | PROVED; hypotheses `2 ≤ w`, `0 < D`, the point is in the star |
| (glue) the three conditions for the first hit times of a path in the star | `path_conditions`, `path_hitTimes` | PROVED; hypotheses `2 ≤ w`, `1`-Lipschitz on `[0, ∞)`, in the star, starts at the centre; `h` is the first hit time (`path_conditions`) or every point at distance `> 1` is reached (`path_hitTimes`) |
| [Ma2026Cyclic] p. 2, for a path in the star | `path_to_sweeps` | PROVED; hypotheses of `path_hitTimes` and `0 < ε` |

NOT FORMALISED here: that a sweep sequence attains equality in eq. (2) (not used by #952), the
reduction to cyclic sweeps (#7562), the value of cyclic sweeps (#7561), the averaging over the
coins of the model (#7564).
-/

namespace MobilityMatters.Survey.LinearSearch.RaysHitSweeps

open Finset MeasureTheory
open MobilityMatters.Assemble.Search
open MobilityMatters.Techniques.Search.Star

/-! ## 1. One sweep -/

/-- **The next sweep.**  All new ground (beyond the frontiers `F ≥ 1`) is reached at a time at least
`C + D`.  Then there are a ray `i` and a new frontier `l > F i` such that all ground beyond the updated
frontiers is reached at a time at least `C + 2 l + D`. -/
theorem next_sweep {w : ℕ} (hw : 2 ≤ w) {h : Fin w → ℝ → ℝ}
    (hopp : ∀ i j D D', i ≠ j → 1 < D → 1 < D' → h j D' ≤ h i D → h j D' + D' + D ≤ h i D)
    {F : Fin w → ℝ} {C : ℝ} (hF : ∀ i, 1 ≤ F i) (hinv : ∀ i D, F i < D → C + D ≤ h i D) :
    ∃ i l, F i < l ∧ ∀ j D, Function.update F i l j < D → C + 2 * l + D ≤ h j D := by
  classical
  have : Nontrivial (Fin w) := Fin.nontrivial_iff_two_le.2 hw
  -- the first time of new ground on ray `i`
  set g : Fin w → ℝ := fun i => sInf (h i '' Set.Ioi (F i)) with hg
  have hne : ∀ i, (h i '' Set.Ioi (F i)).Nonempty := fun i =>
    ⟨_, F i + 1, by simp, rfl⟩
  have hbdd : ∀ i, BddBelow (h i '' Set.Ioi (F i)) := fun i => by
    refine ⟨C + F i, ?_⟩
    rintro _ ⟨D, hD, rfl⟩
    have hD' : F i < D := hD
    linarith [hinv i D hD']
  have g_le : ∀ i D, F i < D → g i ≤ h i D := fun i D hD => csInf_le (hbdd i) ⟨D, hD, rfl⟩
  have g_ge : ∀ i c, (∀ D, F i < D → c ≤ h i D) → c ≤ g i := fun i c hc =>
    le_csInf (hne i) (by rintro _ ⟨D, hD, rfl⟩; exact hc D hD)
  have g_approx : ∀ i x, g i < x → ∃ D, F i < D ∧ h i D < x := fun i x hx => by
    obtain ⟨_, ⟨D, hD, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne i) hx
    exact ⟨D, hD, hlt⟩
  -- the first ray, and the first of the other rays
  obtain ⟨i, hi⟩ := Finite.exists_min g
  obtain ⟨k, hk⟩ := exists_ne i
  obtain ⟨j₀, hj₀, hmin⟩ := (univ.erase i).exists_min_image g ⟨k, by simp [hk]⟩
  have hj₀i : j₀ ≠ i := ne_of_mem_erase hj₀
  have hmin' : ∀ j, j ≠ i → g j₀ ≤ g j := fun j hj => hmin j (by simp [hj])
  have hsep : g i + 2 ≤ g j₀ := by
    refine g_ge _ _ fun D' hD' => ?_
    obtain ⟨D, hD, hlt⟩ := g_approx i (g i + 1) (by linarith)
    have hD1 : 1 < D := lt_of_le_of_lt (hF i) hD
    have hD1' : 1 < D' := lt_of_le_of_lt (hF j₀) hD'
    rcases le_total (h i D) (h j₀ D') with hc | hc
    · have := hopp j₀ i D' D hj₀i hD1' hD1 hc
      linarith [g_le i D hD]
    · have := hopp i j₀ D D' hj₀i.symm hD1 hD1' hc
      linarith [g_le j₀ D' hD', hi j₀]
  -- the extent of the sweep
  set S : Set ℝ := {D | F i < D ∧ h i D < g j₀} with hS
  obtain ⟨D₀, hD₀, hlt₀⟩ := g_approx i (g i + 1) (by linarith)
  have hD₀S : D₀ ∈ S := ⟨hD₀, by linarith⟩
  have hSb : BddAbove S := ⟨g j₀ - C, fun D hD => by linarith [hinv i D hD.1, hD.2]⟩
  have hother : ∀ j D, j ≠ i → F j < D → C + 2 * sSup S + D ≤ h j D := by
    intro j D hj hD
    have hup : sSup S ≤ (h j D - D - C) / 2 := by
      refine csSup_le ⟨D₀, hD₀S⟩ fun D' hD' => ?_
      have hle : h i D' ≤ h j D := hD'.2.le.trans ((hmin' j hj).trans (g_le j D hD))
      have := hopp j i D D' hj (lt_of_le_of_lt (hF j) hD) (lt_of_le_of_lt (hF i) hD'.1) hle
      linarith [hinv i D' hD'.1]
    linarith
  have hl : F i < sSup S := lt_of_lt_of_le hD₀ (le_csSup hSb hD₀S)
  refine ⟨i, sSup S, hl, fun j D hD => ?_⟩
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self] at hD
    have hDF : F j < D := hl.trans hD
    have hD1 : 1 < D := lt_of_le_of_lt (hF j) hDF
    have hnot : g j₀ ≤ h j D := by
      by_contra hcon
      push Not at hcon
      exact absurd (le_csSup hSb ⟨hDF, hcon⟩) (not_le.mpr hD)
    -- new ground of another ray is reached no later
    obtain ⟨D', hD', hle⟩ : ∃ D', F j₀ < D' ∧ h j₀ D' ≤ h j D := by
      rcases hnot.lt_or_eq with hlt | heq
      · obtain ⟨D', hD', h'⟩ := g_approx j₀ _ hlt
        exact ⟨D', hD', h'.le⟩
      · exfalso
        have : g j₀ + D ≤ g j₀ := by
          refine g_ge _ _ fun D' hD' => ?_
          have hD1' : 1 < D' := lt_of_le_of_lt (hF j₀) hD'
          have := hopp j₀ j D' D hj₀i hD1' hD1 (heq ▸ g_le j₀ D' hD')
          linarith
        linarith
    have hD1' : 1 < D' := lt_of_le_of_lt (hF j₀) hD'
    have h1 := hopp j j₀ D D' hj₀i.symm hD1 hD1' hle
    have h2 := hother j₀ D' hj₀i hD'
    linarith
  · rw [Function.update_of_ne hj] at hD
    exact hother j D hj hD

/-! ## 2. The sequence of sweeps -/

/-- **From hit times to sweeps.**  Hit times `h` with `D ≤ h i D` and the rule for two rays give
admissible sweeps `(P, l)` with frontiers `F`, such that a point beyond the frontier `F t i` is hit only
after the first `t` round trips and the way to it. -/
theorem exists_sweeps {w : ℕ} (hw : 2 ≤ w) {h : Fin w → ℝ → ℝ}
    (hge : ∀ i D, 1 < D → D ≤ h i D)
    (hopp : ∀ i j D D', i ≠ j → 1 < D → 1 < D' → h j D' ≤ h i D → h j D' + D' + D ≤ h i D) :
    ∃ (P : ℕ → Fin w) (l : ℕ → ℝ) (F : ℕ → Fin w → ℝ),
      (∀ i, F 0 i = 1) ∧ (∀ t, F (t + 1) = Function.update (F t) (P t) (l t)) ∧
      (∀ t, F t (P t) < l t) ∧ (∀ i M, ∃ t, M < F t i) ∧ (∀ t i, 1 ≤ F t i) ∧
      ∀ t i D, F t i < D → 2 * ∑ s ∈ range t, l s + D ≤ h i D := by
  classical
  let St := {p : (Fin w → ℝ) × ℝ // (∀ i, 1 ≤ p.1 i) ∧ ∀ i D, p.1 i < D → p.2 + D ≤ h i D}
  have hstep : ∀ s : St, ∃ q : Fin w × ℝ, s.1.1 q.1 < q.2 ∧
      ∀ j D, Function.update s.1.1 q.1 q.2 j < D → s.1.2 + 2 * q.2 + D ≤ h j D := fun s => by
    obtain ⟨i, l, h1, h2⟩ := next_sweep hw hopp s.2.1 s.2.2
    exact ⟨(i, l), h1, h2⟩
  choose q hq1 hq2 using hstep
  let nxt : St → St := fun s =>
    ⟨(Function.update s.1.1 (q s).1 (q s).2, s.1.2 + 2 * (q s).2), by
      refine ⟨fun i => ?_, hq2 s⟩
      by_cases hi : i = (q s).1
      · subst hi
        simpa using (s.2.1 _).trans (hq1 s).le
      · simpa [Function.update_of_ne hi] using s.2.1 i⟩
  let s₀ : St := ⟨(fun _ => 1, 0), fun _ => le_rfl, fun i D hD => by simpa using hge i D hD⟩
  let s : ℕ → St := fun t => Nat.rec s₀ (fun _ x => nxt x) t
  have hC : ∀ t, (s t).1.2 = 2 * ∑ r ∈ range t, (q (s r)).2 := by
    intro t
    induction t with
    | zero => simp [s, s₀]
    | succ t ih =>
      rw [sum_range_succ, mul_add, ← ih]
  have htime : ∀ t i D, (s t).1.1 i < D → 2 * ∑ r ∈ range t, (q (s r)).2 + D ≤ h i D := by
    intro t i D hD
    rw [← hC]
    exact (s t).2.2 i D hD
  have hl1 : ∀ t, 1 ≤ (q (s t)).2 := fun t => ((s t).2.1 _).trans (hq1 (s t)).le
  refine ⟨fun t => (q (s t)).1, fun t => (q (s t)).2, fun t => (s t).1.1, fun _ => rfl,
    fun _ => rfl, fun t => hq1 (s t), fun i M => ?_, fun t => (s t).2.1, htime⟩
  by_contra hcon
  push Not at hcon
  have hall : ∀ t : ℕ, 2 * (t : ℝ) + (max M 1 + 1) ≤ h i (max M 1 + 1) := by
    intro t
    have h1 := htime t i (max M 1 + 1) (by linarith [hcon t, le_max_left M 1])
    have h2 : (t : ℝ) ≤ ∑ r ∈ range t, (q (s r)).2 := by
      simpa using card_nsmul_le_sum (range t) (fun r => (q (s r)).2) 1 fun r _ => hl1 r
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (h i (max M 1 + 1))
  have := hall n
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith [le_max_right M 1]

/-- **The unsuccessful round trips before `D` is hit**: the sweeps after which the frontier of ray `i`
is still below `D` are complete round trips made before the hit. -/
theorem waste_le {w : ℕ} {h : Fin w → ℝ → ℝ} (hge : ∀ i D, 1 < D → D ≤ h i D)
    {l : ℕ → ℝ} {F : ℕ → Fin w → ℝ} (hl : ∀ t, 0 ≤ l t)
    (htime : ∀ t i D, F t i < D → 2 * ∑ s ∈ range t, l s + D ≤ h i D)
    (i : Fin w) {D : ℝ} (hD : 1 < D) (n : ℕ) :
    D + ∑ t ∈ range n, (if F (t + 1) i < D then 2 * l t else 0) ≤ h i D := by
  induction n with
  | zero => simpa using hge i D hD
  | succ n ih =>
    by_cases hn : F (n + 1) i < D
    · have h1 := htime (n + 1) i D hn
      have h2 : ∑ t ∈ range (n + 1), (if F (t + 1) i < D then 2 * l t else 0) ≤
          ∑ t ∈ range (n + 1), 2 * l t := by
        refine sum_le_sum fun t _ => ?_
        split_ifs
        · exact le_rfl
        · linarith [hl t]
      rw [← mul_sum] at h2
      linarith
    · rw [sum_range_succ, ite_eq_right hn, add_zero]
      exact ih

/-! ## 3. The integral -/

/-- `∫_{x > c} A x^a = A c^(a+1) / (-a-1)` for `a < -1`, as a lower integral. -/
theorem lintegral_const_rpow {A a c : ℝ} (hA : 0 ≤ A) (ha : a < -1) (hc : 0 < c) :
    ∫⁻ x in Set.Ioi c, ENNReal.ofReal (A * x ^ a) =
      ENNReal.ofReal (A * (c ^ (a + 1) / (-a - 1))) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt ha hc).const_mul A)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun x hx =>
      mul_nonneg hA (Real.rpow_nonneg (hc.trans hx).le a))),
    integral_const_mul, integral_Ioi_rpow_of_lt ha hc, show -a - 1 = -(a + 1) by ring, div_neg,
    neg_div]

/-- **Piece B of #952.**  Hit times on `w ≥ 2` rays with `D ≤ h i D` and the rule for two rays cost,
under the uniform ray and the density `ε D^(-(1+ε))` on `D > 1`, at least as much as some admissible
sweeps `(P, l)`: the expected ratio is at least `1 + (2 ε / (w (1+ε))) K(ε, P, l)`. -/
theorem hits_to_sweeps {w : ℕ} (hw : 2 ≤ w) {ε : ℝ} (hε : 0 < ε) {h : Fin w → ℝ → ℝ}
    (hge : ∀ i D, 1 < D → D ≤ h i D)
    (hopp : ∀ i j D D', i ≠ j → 1 < D → 1 < D' → h j D' ≤ h i D → h j D' + D' + D ≤ h i D) :
    ∃ (P : ℕ → Fin w) (l : ℕ → ℝ) (F : ℕ → Fin w → ℝ),
      (∀ i, F 0 i = 1) ∧ (∀ t, F (t + 1) = Function.update (F t) (P t) (l t)) ∧
      (∀ t, F t (P t) < l t) ∧ (∀ i M, ∃ t, M < F t i) ∧
      1 + ENNReal.ofReal (2 * ε / (w * (1 + ε))) *
          ∑' t, ENNReal.ofReal (l t * ∑ i, F (t + 1) i ^ (-(1 + ε))) ≤
        ENNReal.ofReal (1 / w) *
          ∑ i, ∫⁻ D in Set.Ioi (1 : ℝ), ENNReal.ofReal (h i D / D * (ε * D ^ (-(1 + ε)))) := by
  classical
  obtain ⟨P, l, F, hF0, hF, hadm, hunb, hF1, htime⟩ := exists_sweeps hw hge hopp
  refine ⟨P, l, F, hF0, hF, hadm, hunb, ?_⟩
  have hl : ∀ t, 0 ≤ l t := fun t => by linarith [hF1 t (P t), hadm t]
  have hw0 : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  -- the waste of sweep `t` for the targets of ray `i`
  let T : Fin w → ℕ → ℝ → ENNReal := fun i t D =>
    ENNReal.ofReal ((if F (t + 1) i < D then 2 * l t else 0) * (ε * D ^ (-(2 + ε))))
  have hTi : ∀ i t, T i t = (Set.Ioi (F (t + 1) i)).indicator
      fun D => ENNReal.ofReal (2 * l t * ε * D ^ (-(2 + ε))) := by
    intro i t
    funext D
    by_cases hD : F (t + 1) i < D
    · rw [Set.indicator_of_mem (show D ∈ Set.Ioi (F (t + 1) i) from hD)]
      simp only [T, ite_eq_left hD, mul_assoc]
    · rw [Set.indicator_of_notMem (show D ∉ Set.Ioi (F (t + 1) i) from hD)]
      simp only [T, ite_eq_right hD, zero_mul, ENNReal.ofReal_zero]
  have hTm : ∀ i t, Measurable (T i t) := fun i t => by
    rw [hTi]
    exact Measurable.indicator (by fun_prop) measurableSet_Ioi
  have hTint : ∀ i t, ∫⁻ D in Set.Ioi (1 : ℝ), T i t D =
      ENNReal.ofReal (2 * ε / (1 + ε) * (l t * F (t + 1) i ^ (-(1 + ε)))) := by
    intro i t
    have hc : 1 ≤ F (t + 1) i := hF1 _ _
    rw [hTi, setLIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, sup_eq_left.2 hc,
      lintegral_const_rpow (mul_nonneg (by linarith [hl t]) hε.le) (by linarith) (by linarith)]
    congr 1
    rw [show -(2 + ε) + 1 = -(1 + ε) by ring, show -(-(2 + ε)) - 1 = 1 + ε by ring]
    ring
  -- the pointwise bound
  have hpt : ∀ i, ∀ D ∈ Set.Ioi (1 : ℝ),
      ENNReal.ofReal (ε * D ^ (-(1 + ε))) + ∑' t, T i t D ≤
        ENNReal.ofReal (h i D / D * (ε * D ^ (-(1 + ε)))) := by
    intro i D hD
    have hD1 : (1 : ℝ) < D := hD
    have hD0 : 0 < D := by linarith
    have hr : 0 ≤ ε * D ^ (-(2 + ε)) := mul_nonneg hε.le (Real.rpow_nonneg hD0.le _)
    have hρ : ε * D ^ (-(1 + ε)) = D * (ε * D ^ (-(2 + ε))) := by
      rw [show -(1 + ε) = 1 + -(2 + ε) by ring, Real.rpow_add hD0, Real.rpow_one]
      ring
    have hite : ∀ t, 0 ≤ (if F (t + 1) i < D then 2 * l t else 0) := fun t => by
      split_ifs
      · linarith [hl t]
      · exact le_rfl
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
    refine iSup_le fun n => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun t _ => mul_nonneg (hite t) hr,
      ← ENNReal.ofReal_add (by rw [hρ]; positivity)
        (sum_nonneg fun t _ => mul_nonneg (hite t) hr)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← sum_mul, hρ, ← add_mul, ← mul_assoc (h i D / D), div_mul_cancel₀ _ hD0.ne']
    exact mul_le_mul_of_nonneg_right (waste_le hge hl htime i hD1 n) hr
  -- one ray
  have hray : ∀ i, 1 + ∑' t, ENNReal.ofReal (2 * ε / (1 + ε) * (l t * F (t + 1) i ^ (-(1 + ε)))) ≤
      ∫⁻ D in Set.Ioi (1 : ℝ), ENNReal.ofReal (h i D / D * (ε * D ^ (-(1 + ε)))) := by
    intro i
    refine le_trans (le_of_eq ?_) (setLIntegral_mono' measurableSet_Ioi (hpt i))
    rw [lintegral_add_left (by fun_prop), lintegral_tsum fun t => (hTm i t).aemeasurable,
      lintegral_const_rpow hε.le (by linarith) one_pos]
    congr 1
    · rw [Real.one_rpow, show -(-(1 + ε)) - 1 = ε by ring, mul_one_div_cancel hε.ne',
        ENNReal.ofReal_one]
    · exact tsum_congr fun t => (hTint i t).symm
  -- all rays
  have hpow : ∀ t i, 0 ≤ l t * F (t + 1) i ^ (-(1 + ε)) := fun t i =>
    mul_nonneg (hl t) (Real.rpow_nonneg (by linarith [hF1 (t + 1) i]) _)
  have hc0 : 0 ≤ 2 * ε / (1 + ε) := by positivity
  have hsum : ∑ i, (1 + ∑' t, ENNReal.ofReal (2 * ε / (1 + ε) * (l t * F (t + 1) i ^ (-(1 + ε))))) =
      ENNReal.ofReal w + ENNReal.ofReal (2 * ε / (1 + ε)) *
        ∑' t, ENNReal.ofReal (l t * ∑ i, F (t + 1) i ^ (-(1 + ε))) := by
    rw [sum_add_distrib, ← Summable.tsum_finsetSum fun _ _ => ENNReal.summable,
      ← ENNReal.tsum_mul_left]
    congr 1
    · simp
    · refine tsum_congr fun t => ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hc0 (hpow t i), ← mul_sum, ← mul_sum,
        ENNReal.ofReal_mul hc0]
  calc 1 + ENNReal.ofReal (2 * ε / (w * (1 + ε))) *
          ∑' t, ENNReal.ofReal (l t * ∑ i, F (t + 1) i ^ (-(1 + ε)))
      = ENNReal.ofReal (1 / w) * (ENNReal.ofReal w + ENNReal.ofReal (2 * ε / (1 + ε)) *
          ∑' t, ENNReal.ofReal (l t * ∑ i, F (t + 1) i ^ (-(1 + ε)))) := by
        rw [mul_add (ENNReal.ofReal (1 / w)), ← mul_assoc (ENNReal.ofReal (1 / w)), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hw0.ne', ENNReal.ofReal_one]
        congr 3
        field_simp
    _ ≤ _ := by
        rw [← hsum]
        gcongr with i
        exact hray i

/-! ## 4. The hit times of a path in the star -/

/-- A point of the star whose separating value for ray `i` is that of the point of ray `i` at depth
`D > 0` is that point. -/
theorem eq_rayPoint_of_sep {w : ℕ} (hw : 2 ≤ w) {i : ℕ} {D : ℝ} (hD : 0 < D)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ starPlane w) (hs : sep w i p = D * (1 - kap' w)) :
    p = rayPoint w i D := by
  obtain ⟨r, a, rfl, ha⟩ := hp
  have hk := kap_lt_kap' hw
  have hk1 := kap'_lt_one hw
  rw [sep_rayPoint w i r ha] at hs
  have hpos : 0 < D * (1 - kap' w) := mul_pos hD (by linarith)
  rcases cos_dich hw ((r : ℤ) - i) with hc | hc
  · rw [hc] at hs
    have haD : a = D := mul_right_cancel₀ (by linarith : (1 - kap' w) ≠ 0) hs
    subst haD
    have hang : 2 * Real.pi * (((r : ℤ) - i : ℤ) : ℝ) / w =
        2 * Real.pi * (r : ℝ) / w - 2 * Real.pi * (i : ℝ) / w := by
      push_cast; ring
    rw [hang, Real.cos_sub] at hc
    have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi * (r : ℝ) / w)
    have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi * (i : ℝ) / w)
    have hcos : Real.cos (2 * Real.pi * (r : ℝ) / w) = Real.cos (2 * Real.pi * (i : ℝ) / w) := by
      nlinarith [sq_nonneg (Real.cos (2 * Real.pi * (r : ℝ) / w) - Real.cos (2 * Real.pi * (i : ℝ) / w)),
        sq_nonneg (Real.sin (2 * Real.pi * (r : ℝ) / w) - Real.sin (2 * Real.pi * (i : ℝ) / w))]
    have hsin : Real.sin (2 * Real.pi * (r : ℝ) / w) = Real.sin (2 * Real.pi * (i : ℝ) / w) := by
      nlinarith [sq_nonneg (Real.cos (2 * Real.pi * (r : ℝ) / w) - Real.cos (2 * Real.pi * (i : ℝ) / w)),
        sq_nonneg (Real.sin (2 * Real.pi * (r : ℝ) / w) - Real.sin (2 * Real.pi * (i : ℝ) / w))]
    simp only [rayPoint, hcos, hsin]
  · exfalso
    have := mul_nonneg ha (show 0 ≤ kap' w -
      Real.cos (2 * Real.pi * (((r : ℤ) - i : ℤ) : ℝ) / w) by linarith)
    linarith

/-- **The three conditions for a path.**  Let `g` be a `1`-Lipschitz path in the star of `w ≥ 2` rays
that starts at the centre, and let `h i D` be the first time it is at distance `D > 1` on ray `i`.  Then
`D ≤ h i D`; `h i D + (D' - D) ≤ h i D'` for `D ≤ D'`; and a hit on another ray costs the way through
the centre. -/
theorem path_conditions {w : ℕ} (hw : 2 ≤ w) {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → dist (g s) (g t) ≤ t - s)
    (hstar : ∀ t, 0 ≤ t → g t ∈ starPlane w) (h0 : g 0 = 0) {h : Fin w → ℝ → ℝ}
    (hh : ∀ (i : Fin w) D, 1 < D → IsLeast {t | 0 ≤ t ∧ g t = rayPoint w i D} (h i D)) :
    (∀ i D, 1 < D → D ≤ h i D) ∧
    (∀ i D D', 1 < D → D ≤ D' → h i D + (D' - D) ≤ h i D') ∧
    (∀ i j D D', i ≠ j → 1 < D → 1 < D' → h j D' ≤ h i D → h j D' + D' + D ≤ h i D) := by
  refine ⟨fun i D hD => ?_, fun i D D' hD hDD' => ?_, fun i j D D' hij hD hD' hle => ?_⟩
  · obtain ⟨⟨ht0, ht⟩, -⟩ := hh i D hD
    have := hlip 0 _ le_rfl ht0
    rw [h0, ht, dist_comm, dist_rayPoint_zero, abs_of_pos (by linarith)] at this
    linarith
  · obtain ⟨⟨ht0, ht⟩, -⟩ := hh i D' (by linarith)
    have hk1 := kap'_lt_one hw
    have hc : ContinuousOn (fun u => sep w i (g u)) (Set.Icc 0 (h i D')) :=
      (sep_continuous w i).comp_continuousOn
        ((continuousOn_of_lip hlip).mono fun u hu => hu.1)
    have hmem : D * (1 - kap' w) ∈
        Set.Icc (sep w i (g 0)) (sep w i (g (h i D'))) := by
      rw [h0, sep_zero, ht, sep_self w i (by linarith)]
      exact ⟨mul_nonneg (by linarith) (by linarith),
        mul_le_mul_of_nonneg_right hDD' (by linarith)⟩
    obtain ⟨u, hu, hus⟩ := intermediate_value_Icc ht0 hc hmem
    have hgu : g u = rayPoint w i D :=
      eq_rayPoint_of_sep hw (by linarith) (hstar u hu.1) hus
    have h1 : h i D ≤ u := (hh i D hD).2 ⟨hu.1, hgu⟩
    have h2 := hlip u _ hu.1 hu.2
    rw [hgu, ht, dist_rayPoint_same, abs_sub_comm, abs_of_nonneg (by linarith)] at h2
    linarith
  · obtain ⟨⟨hs0, hs⟩, -⟩ := hh j D' hD'
    obtain ⟨⟨-, ht⟩, -⟩ := hh i D hD
    obtain ⟨u, hu1, hu2, hu⟩ := crossing hw hlip hstar hs0 hle j.isLt i.isLt
      (fun e => hij (Fin.ext e).symm) (by linarith) (by linarith) hs ht
    have h1 := hlip _ u hs0 hu1.le
    have h2 := hlip u _ (hs0.trans hu1.le) hu2.le
    rw [hs, hu, dist_rayPoint_zero, abs_of_pos (by linarith)] at h1
    rw [ht, hu, dist_comm, dist_rayPoint_zero, abs_of_pos (by linarith)] at h2
    linarith

/-- **The hit times of a path that reaches every point.**  A `1`-Lipschitz path in the star of `w ≥ 2`
rays that starts at the centre and reaches every point at distance `D > 1` has first hit times, and
they satisfy the three conditions. -/
theorem path_hitTimes {w : ℕ} (hw : 2 ≤ w) {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → dist (g s) (g t) ≤ t - s)
    (hstar : ∀ t, 0 ≤ t → g t ∈ starPlane w) (h0 : g 0 = 0)
    (hreach : ∀ (i : Fin w) D, 1 < D → ∃ t, 0 ≤ t ∧ g t = rayPoint w i D) :
    ∃ h : Fin w → ℝ → ℝ,
      (∀ (i : Fin w) D, 1 < D → IsLeast {t | 0 ≤ t ∧ g t = rayPoint w i D} (h i D)) ∧
      (∀ i D, 1 < D → D ≤ h i D) ∧
      (∀ i D D', 1 < D → D ≤ D' → h i D + (D' - D) ≤ h i D') ∧
      (∀ i j D D', i ≠ j → 1 < D → 1 < D' → h j D' ≤ h i D → h j D' + D' + D ≤ h i D) := by
  have hex : ∀ (i : Fin w) D, ∃ a, 1 < D →
      IsLeast {t | 0 ≤ t ∧ g t = rayPoint w i D} a := fun i D => by
    by_cases hD : 1 < D
    · obtain ⟨a, ha0, ha, hmin⟩ :=
        MobilityMatters.Survey.EvacuationDisk.WirelessLower.hit_spec (γ := g)
          (fun s t hs hst => by simpa using hlip s t hs hst) (hreach i D hD)
      exact ⟨a, fun _ => ⟨⟨ha0, ha⟩, fun t ht => hmin t ht.1 ht.2⟩⟩
    · exact ⟨0, fun h => absurd h hD⟩
  choose h hh using hex
  exact ⟨h, hh, path_conditions hw hlip hstar h0 hh⟩

/-- **From a path to sweeps.**  The first hit times of a `1`-Lipschitz path in the star that starts at
the centre and reaches every point at distance `> 1` cost at least as much as some admissible sweeps. -/
theorem path_to_sweeps {w : ℕ} (hw : 2 ≤ w) {ε : ℝ} (hε : 0 < ε)
    {g : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → dist (g s) (g t) ≤ t - s)
    (hstar : ∀ t, 0 ≤ t → g t ∈ starPlane w) (h0 : g 0 = 0)
    (hreach : ∀ (i : Fin w) D, 1 < D → ∃ t, 0 ≤ t ∧ g t = rayPoint w i D) :
    ∃ h : Fin w → ℝ → ℝ,
      (∀ (i : Fin w) D, 1 < D → IsLeast {t | 0 ≤ t ∧ g t = rayPoint w i D} (h i D)) ∧
      ∃ (P : ℕ → Fin w) (l : ℕ → ℝ) (F : ℕ → Fin w → ℝ),
        (∀ i, F 0 i = 1) ∧ (∀ t, F (t + 1) = Function.update (F t) (P t) (l t)) ∧
        (∀ t, F t (P t) < l t) ∧ (∀ i M, ∃ t, M < F t i) ∧
        1 + ENNReal.ofReal (2 * ε / (w * (1 + ε))) *
            ∑' t, ENNReal.ofReal (l t * ∑ i, F (t + 1) i ^ (-(1 + ε))) ≤
          ENNReal.ofReal (1 / w) *
            ∑ i, ∫⁻ D in Set.Ioi (1 : ℝ), ENNReal.ofReal (h i D / D * (ε * D ^ (-(1 + ε)))) := by
  obtain ⟨h, hh, hge, -, hopp⟩ := path_hitTimes hw hlip hstar h0 hreach
  exact ⟨h, hh, hits_to_sweeps hw hε hge hopp⟩

end MobilityMatters.Survey.LinearSearch.RaysHitSweeps
