module

public import MobilityMatters.Survey.MovingTargetSearch.Models.LineOneAwayNone
public import MobilityMatters.Survey.MovingTargetSearch.ColemanAwayEngine

@[expose] public section

/-!
Source: Coleman2024Linear, Algorithm 2 and Theorem 3, p.18, (3.1).
| Source (Coleman2024Linear) | Lean name | Status |
| --- | --- | --- |
| Theorem 3, p.18, (3.1): bound in speed and distance | noneBound_eq | PROVED |
| Algorithm 2, p.18: fixed-scale outward leg | none_outward | PROVED |
| Theorem 3, p.18, (3.1): fixed scale-1 plan (`p 1`, the same for every d), admissibility and ratio upper bound | none_engine | PROVED for SourcePlan |
Use the same excursion schedule at scale 1. Direct outward-leg capture gives
1+(F(d/(1-u))-1)/d, the upper bound of Theorem 3. Lemma 11 (p.17) for
arbitrary strategies is not formalised.
-/
namespace MobilityMatters.Survey.MovingTargetSearch.ColemanAway

open scoped BigOperators

open MobilityMatters.Assemble.MovingTarget
open MobilityMatters.Survey.MovingTargetSearch.Models

noncomputable def noneBound (d u : ℝ) : ℝ :=
  if d / (1-u) ≤ 4 then 1 + 8/d else
    1 + ((5618 : ℝ) / 100 *
      (d / (1-u)) ^ ((4 : ℝ) -
        (Real.logb 2 (Real.logb 2 (d / (1-u)))) ^ (-(2 : ℝ))) - 1) / d

/-- Rewrites `noneBound d u` as `1 + (evasivenessBound (d / (1-u)) - 1) / d`, the form of the bound in Theorem 3 (p.18, (3.1)) in the effective distance `d/(1-u)`. Proved by unfolding both definitions and splitting on `d/(1-u) ≤ 4`; no hypotheses on `d` or `u`. Used in `none_engine` (the `rw [noneBound_eq, ...]` step of the ratio bound). -/
lemma noneBound_eq (d u : ℝ) :
    noneBound d u = 1 + (evasivenessBound (d / (1-u)) - 1) / d := by
  unfold noneBound evasivenessBound
  split_ifs <;> ring

/-- Outward-leg position: if `f` is 1-Lipschitz on `[0,∞)` (`hlip`), starts the leg at `f a = 0` and ends it at `f (a+b) = σ * b` with `σ = ±1`, then at every `t ∈ [a, a+b]` we have `σ * f t = t - a`, i.e. `f` moves at full speed in direction `σ`. Both Lipschitz inequalities (from `a` to `t` and from `t` to `a+b`) are tight, which forces equality. Used in `none_engine` to get the searcher position at the capture time `T` (`hposition`). -/
lemma none_outward (f : ℝ → ℝ) (σ a b t : ℝ)
    (hσ : σ = 1 ∨ σ = -1)
    (hlip : ∀ s t, 0 ≤ s → s ≤ t → |f t - f s| ≤ t - s)
    (ha : 0 ≤ a) (hat : a ≤ t) (htb : t ≤ a + b)
    (hstart : f a = 0) (hend : f (a + b) = σ * b) :
    σ * f t = t - a := by
  have hleft := hlip a t ha hat
  have hright := hlip t (a+b) (le_trans ha hat) htb
  rw [hstart, sub_zero] at hleft
  rw [hend] at hright
  obtain ⟨hl, hu⟩ := abs_le.mp hleft
  obtain ⟨hrl, hru⟩ := abs_le.mp hright
  rcases hσ with hσ | hσ <;> rw [hσ] at hrl hru ⊢ <;> nlinarith

/-- Theorem 3 (Coleman2024Linear, p.18, (3.1)) for the one-away/none model `axes_line_one_away_none`, for any `SourcePlan p`: the scale-1 strategy `lineStrategy 1 (fun _ => p 1) (fun w => noneBound w.d w.u)` is `Admissible` and, for every `WellFormed` world `w`, `CapturesWithin` it, i.e. captures by time `noneBound w.d w.u * optTime w`. The capture time is `T = (d + a)/(1-u)` with `a = returnTime guess n`, found on the outward leg of round `n` (via `round_bound` and `none_outward`) and bounded by `noneBound_eq`. Used in `ColemanAway.lean` (line 107: `obtain ⟨hadm, hcap⟩ := none_engine p hp`). Lemma 11 (p.17) for arbitrary strategies is not formalised. -/
theorem none_engine (p : ℝ → ℝ → ℝ) (hp : SourcePlan p) :
    Admissible axes_line_one_away_none
      (lineStrategy 1 (fun _ => p 1) (fun w => noneBound w.d w.u)) ∧
    ∀ w, WellFormed axes_line_one_away_none w →
      CapturesWithin (lineStrategy 1 (fun _ => p 1) (fun w => noneBound w.d w.u)) w := by
  obtain ⟨hzero, hlip, hround⟩ := hp 1 le_rfl
  constructor
  · apply lineStrategy_admissible axes_line_one_away_none 1 rfl rfl
    · intro w hw
      exact hzero
    · intro w hw
      exact hlip
    · intro w w' hw hw' hs
      rfl
  · intro w hw
    have hm : w.m = 2 := hw.2.1.1
    have hr : w.ray < 2 := hw.2.1.2
    have htow : w.toward = false := hw.2.2.1
    have hd : 1 ≤ w.d := hw.2.2.2.1
    have hu : 0 ≤ w.u := hw.2.2.2.2.1
    have hu1 : w.u < 1 := hw.2.2.2.2.2 htow
    have hq : 0 < 1 - w.u := by linarith
    have hdpos : 0 < w.d := by linarith
    have hD : 1 ≤ w.d / (1-w.u) := (le_div_iff₀ hq).2 (by linarith)
    obtain ⟨n, hn, hguess, hbound⟩ := round_bound (w.d / (1-w.u)) hD w.ray hr
    let a := returnTime guess n
    let b := guess n + (guess n - 1) * a
    let T := (w.d + a) / (1-w.u)
    have ha : 0 ≤ a := returnTime_nonneg (fun j => by
      have := four_le_guess j
      linarith) n
    have hsign : (-1 : ℝ)^n = side w := by
      rw [neg_one_pow_eq_pow_mod_two, hn]
      rcases (by omega : w.ray = 0 ∨ w.ray = 1) with h | h <;>
        simp [side, h]
    have hside : side w = 1 ∨ side w = -1 := by
      unfold side
      split_ifs <;> simp
    have hstart : p 1 a = 0 := by simpa [a] using (hround n).1
    have hend : p 1 (a+b) = side w * b := by
      simpa [a, b, hsign] using (hround n).2
    have hprod : w.d ≤ guess n * (1-w.u) := (div_le_iff₀ hq).1 hguess
    have hprod1 : 1 ≤ guess n * (1-w.u) := le_trans hd hprod
    have hTeq : T * (1-w.u) = w.d + a := div_mul_cancel₀ _ (ne_of_gt hq)
    have haT : a ≤ T := by
      apply (le_div_iff₀ hq).2
      have := mul_nonneg hu ha
      dsimp [a] at *
      nlinarith
    have hTb : T ≤ a+b := by
      apply (div_le_iff₀ hq).2
      have hmul := mul_nonneg (sub_nonneg.mpr hprod1) ha
      dsimp [b]
      nlinarith
    have hposition := none_outward (p 1) (side w) a b T hside hlip ha haT hTb hstart hend
    have hdist : T-a = w.d + w.u*T := by nlinarith [hTeq]
    have hmeet : p 1 T = side w * targetDist w T := by
      rw [targetDist, htow]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hdist] at hposition
      rcases hside with hs | hs <;> rw [hs] at hposition ⊢ <;> nlinarith
    refine ⟨T, le_trans ha haT, ?_, ?_⟩
    · change T ≤ noneBound w.d w.u * optTime w
      rw [noneBound_eq, optTime, htow]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hratio : 1 + a / w.d ≤
          1 + (evasivenessBound (w.d / (1-w.u)) - 1) / w.d := by
        apply add_le_add_right
        exact (div_le_div_iff_of_pos_right hdpos).2 (by dsimp [a]; linarith)
      have hmul := mul_le_mul_of_nonneg_right hratio
        (le_of_lt (div_pos hdpos hq))
      have hid : T = (1 + a / w.d) * (w.d / (1-w.u)) := by
        dsimp [T]
        field_simp [ne_of_gt hdpos, ne_of_gt hq]
      rw [hid]
      exact hmul
    · intro i
      change (!₂[p 1 T, 0] : EuclideanSpace ℝ (Fin 2)) = targetPos w T
      rw [targetPos_line hm hr, hmeet]

end MobilityMatters.Survey.MovingTargetSearch.ColemanAway
