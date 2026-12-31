module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixRule
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverMono
public import MobilityMatters.Survey.UniformCircleFormation.AsyncPreRegularCoverSixCoverCore

@[expose] public section

/-!
# Uniform circle formation in ASYNC: a companion Pre-regular set formed in the n = 6 continuum is Cautious-Move-reachable or on the chain (Lemma 5.2.31)

Source: [Flocchini2017Uniform] (arXiv version), Lemma 5.2.31 pp. 54-56, Lemma 5.2.30 pp. 53-54,
§4.2.1 pp. 33-34. Subtask of #1135 (sixRule_cover, #1123).

| Source | Lean name | Status |
| --- | --- | --- |
| Lemma 5.2.31 run invariant (companion continuum) | `sixCompanion_formed` | PROVED |
| §4.2.1 monotone radial progress | `sixRun_mono` | PROVED (imported, #1151) |
| Lemma 5.2.31 run invariant, robot form | `sixCompanion_formed_core` | PROVED (imported, #1152, using Lemma 5.2.30 geometry of #1185) |
| (helper) points of a ray at equal distance coincide | `scr_eq_of_dist` | PROVED |

Reduction (proved here): by the robot form either one mover `i` alone moved since `s`, or the
moved points are chain points (second disjunct, verbatim). In the first case `g := pcritRe` sends
each robot's position at `s` to its position at `t + 1`; the still robots stay (`pcrit_track`,
`CautiousPrefix`), the other movers stay by the robot form, and `i` stays on its ray
(`pcrit_ray`, `pcrit_track`). If `i` moved, monotone progress (`sixRun_mono`) and
`scr_eq_of_dist` make the move strict and forwards; `i` was extreme at `s` because its level at
`t + 1` is not past any other mover's level at `s`, and another mover exists: the laggard
conditions of `sixLaggard` at `s`.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

noncomputable section

/-- Two points on one ray from `c` at the same distance from `c` coincide. -/
theorem scr_eq_of_dist {c x y : P} {μ : ℝ} (hμ : 0 < μ) (h : y - c = μ • (x - c))
    (hd : dist x c = dist y c) : y = x := by
  have h1 : dist y c = μ * dist x c := by
    rw [dist_eq_norm, h, norm_smul, Real.norm_of_nonneg hμ.le, dist_eq_norm]
  by_cases hx : dist x c = 0
  · have hxc : x = c := dist_eq_zero.1 hx
    subst hxc
    rw [sub_self, smul_zero] at h
    exact sub_eq_zero.1 h
  · have hμ1 : μ = 1 := by
      have h2 : (μ - 1) * dist x c = 0 := by linarith
      rcases mul_eq_zero.1 h2 with h3 | h3
      · linarith
      · exact absurd h3 hx
    rw [hμ1, one_smul] at h
    exact sub_left_injective h

/-- Lemma 5.2.31 run invariant: a companion Pre-regular set formed after a cautious prefix is in
`sixLaggard` of every prefix configuration, or its moved points are chain points. -/
theorem sixCompanion_formed {Cr : CritRule}
    (hCr : ∀ (S : Finset P) (dir : Bool) (M : Finset P), ¬ IsCoRadial S → ucfClass S = 4 →
      cautiousJob stdWalker stdFinish S = some (dir, M) → ¬ (radialCompletions S M).Finite →
      Cr S = crHalf S ∪ sixRule S)
    {tg : View .none → P} (hG : GenSpec tg stdWalker stdFinish Cr)
    (r : PlaneEventRun axes_async (localAlgo 6 tg)) {start : ℕ} {dir : Bool}
    {movers : Finset (Fin 6)} (hF : FrozenAt r start) (h4 : ucfClass (cfgAt r start) = 4)
    (hinf : ¬ (radialCompletions (cfgAt r start) (movers.image (r.posAt start))).Finite)
    {t : ℕ} (hP : CautiousPrefix stdWalker stdFinish r start t dir movers)
    (hI : ∀ s ≤ t + 1, Function.Injective (r.posAt s)) (hR : IsPreRegular (cfgAt r (t + 1)))
    (s : ℕ) (h1 : start ≤ s) (h2 : s ≤ t)
    (hT : cfgAt r (t + 1) ∈ sixCompanion (cfgAt r s) (movers.image (r.posAt s))) :
    cfgAt r (t + 1) ∈ sixLaggard (cfgAt r s) (movers.image (r.posAt s)) dir ∨
      ∀ p ∈ cfgAt r (t + 1), p ∉ cfgAt r s \ movers.image (r.posAt s) →
        p ∈ sixChainPts (cfgAt r s) (movers.image (r.posAt s)) := by
  have hPs := hP.2 s h1 h2
  dsimp only at hPs
  obtain ⟨-, hcS, -, -, hst⟩ := hPs
  have hIs : Function.Injective (r.posAt s) := hI s (by omega)
  obtain ⟨hst1, hmv1⟩ := pcrit_track (by norm_num) hG r hF hP hI
  have hmono : ∀ i ∈ movers, ∀ s s' : ℕ, start ≤ s → s ≤ s' → s' ≤ t + 1 →
      if dir then
        dist (r.posAt s i) (center (cfgAt r start)) ≤ dist (r.posAt s' i) (center (cfgAt r start))
      else
        dist (r.posAt s' i) (center (cfgAt r start)) ≤ dist (r.posAt s i) (center (cfgAt r start)) :=
    fun i hi _ _ a b c => sixRun_mono (by norm_num) hG r hF hP hI hi a b c
  rcases sixCompanion_formed_core hCr hG r hF h4 hinf hP hI hR hmono s h1 h2 hT with
    ⟨i, hi, ⟨j, hj, hji⟩, hk⟩ | hch
  swap
  · exact Or.inr hch
  left
  refine ⟨hT.1, pcritRe (r.posAt s) (r.posAt (t + 1)), ?_, ?_, ?_⟩
  · unfold cfgAt
    rw [Finset.image_image]
    exact Finset.image_congr (fun k _ => (pcritRe_apply hIs _ k).symm)
  · intro x hx hxM
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    have hk' : k ∉ movers := fun h => hxM (Finset.mem_image_of_mem _ h)
    rw [pcritRe_apply hIs, hst1 k hk', hst k hk']
  · intro x hx
    obtain ⟨k, hkm, rfl⟩ := Finset.mem_image.1 hx
    rw [pcritRe_apply hIs]
    by_cases hki : k = i
    · subst hki
      obtain ⟨κ, hκ, hκe⟩ := pcrit_ray hP h1 h2 hkm
      obtain ⟨κ', hκ', hκe', -, -⟩ := hmv1 k hkm
      have hμ : r.posAt (t + 1) k - center (cfgAt r start) =
          (κ' / κ) • (r.posAt s k - center (cfgAt r start)) := by
        rw [hκe, hκe', smul_smul, div_mul_cancel₀ _ hκ.ne']
      simp only [hcS] at hk ⊢
      refine ⟨⟨κ' / κ, (div_pos hκ' hκ).le, ?_⟩, fun hne => ?_⟩
      · rw [← hμ]
        abel
      have hm := hmono k hkm s (t + 1) h1 (by omega) le_rfl
      have hne' : dist (r.posAt s k) (center (cfgAt r start)) ≠
          dist (r.posAt (t + 1) k) (center (cfgAt r start)) :=
        fun h => hne (scr_eq_of_dist (div_pos hκ' hκ) hμ h)
      cases dir
      · simp only [Bool.false_eq_true, ↓reduceIte] at hm hk ⊢
        refine ⟨?_, lt_of_le_of_ne hm (fun h => hne' h.symm), ?_⟩
        · intro y hy
          obtain ⟨k', hk'm, rfl⟩ := Finset.mem_image.1 hy
          by_cases h' : k' = k
          · subst h'
            exact le_rfl
          · exact le_trans (hk k' hk'm h').2 hm
        · exact ⟨r.posAt s j, Finset.mem_image_of_mem _ hj, (hk j hj hji).2⟩
      · simp only [↓reduceIte] at hm hk ⊢
        refine ⟨?_, lt_of_le_of_ne hm hne', ?_⟩
        · intro y hy
          obtain ⟨k', hk'm, rfl⟩ := Finset.mem_image.1 hy
          by_cases h' : k' = k
          · subst h'
            exact le_rfl
          · exact le_trans hm (hk k' hk'm h').2
        · exact ⟨r.posAt s j, Finset.mem_image_of_mem _ hj, (hk j hj hji).2⟩
    · rw [(hk k hkm hki).1]
      exact ⟨⟨1, zero_le_one, by rw [one_smul]; abel⟩, fun h => absurd rfl h⟩

end

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
