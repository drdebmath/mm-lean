module

public import MobilityMatters.Survey.UniformCircleFormation.AsyncFiveRules
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCirclePhases
public import MobilityMatters.Survey.UniformCircleFormation.AsyncCircleStdRulesOk

@[expose] public section

/-!
# Uniform circle formation in ASYNC, five robots: walkers on footprints, none for one class

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.3 (pp. 73-75). Subtask of #731.

| Source | Lean statement | Status |
| --- | --- | --- |
| definition of `W(S)` (p. 29), read on footprints | `fiveWalker_foot` | PROVED |
| p. 73: one analogy class, no walkers | `fiveWalker_none` | PROVED |
| helper: an aperiodic set has more than one class | `fwo_not_aperiodic_of_one_class` | PROVED |

Proof of `fiveWalker_none`. The new walker cases of `walkersOnSEC5` need an aperiodic set
(Uni- or Bi-aperiodic). If all points share one angle sequence `μ = m`, each clockwise sequence
`α^(z)` is `m` or its reverse, so the period is at most `2 < 5`: the set is not aperiodic and the
walkers are those of `walkersOnSEC`, empty for one class.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncCircle

open Classical
open MobilityMatters.Plane

/-- A set with a single analogy class has at most two clockwise angle sequences, hence is not
aperiodic once it has more than two points. -/
theorem fwo_not_aperiodic_of_one_class {T : Finset P} (hcard : 2 < T.card)
    (h1 : numClasses T = 1) : ¬ IsAperiodic T := by
  intro hA
  obtain ⟨m, hm⟩ := Finset.card_eq_one.1 h1
  have hsub : T.image (alphaSeq T) ⊆ {m, m.reverse} := by
    intro l hl
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hl
    have hmz : mu T z = m := by
      have : mu T z ∈ T.image (mu T) := Finset.mem_image_of_mem _ hz
      rw [hm] at this
      exact Finset.mem_singleton.1 this
    rcases lcl_mu_cases T z with h | h
    · rw [Finset.mem_insert]; left; rw [← h, hmz]
    · rw [Finset.mem_insert, Finset.mem_singleton]; right
      rw [← hmz, h]
      unfold betaSeq
      rw [List.reverse_reverse]
  have hle := Finset.card_le_card hsub
  have h2 : ({m, m.reverse} : Finset (List ℝ)).card ≤ 2 := Finset.card_le_two
  unfold IsAperiodic period at hA
  omega

/-- `RulesOk.walker_foot` for `fiveWalker` at `n = 5`. -/
theorem fiveWalker_foot : ∀ S : Finset P, S.card = 5 → IsValid S → IsWaiting S →
    fiveWalker S = S.filter fun x => foot S x ∈ fiveWalker (footSet S) := by
  intro S _ hS _
  classical
  have hr := ft_radius_pos hS
  have hcr := sro_footSet_cr hS
  have hon : ∀ t ∈ footSet S, OnSEC (footSet S) t := (std_footSet_valid hS).2
  have hfix : ∀ t ∈ footSet S, foot (footSet S) t = t :=
    fun t ht => sro_foot_self (by rw [hcr.2]; exact hr) (hon t ht)
  have hff : footSet (footSet S) = footSet S := by
    show (footSet S).image (foot (footSet S)) = footSet S
    rw [Finset.image_congr (g := id) (fun t ht => hfix t ht), Finset.image_id]
  unfold fiveWalker
  apply Finset.filter_congr
  intro x hx
  have hm : foot S x ∈ footSet S := Finset.mem_image_of_mem _ hx
  rw [Finset.mem_filter, hfix _ hm, hff]
  exact ⟨fun h => ⟨hm, h⟩, fun h => h.2⟩

/-- `RulesOk.walker_none` for `fiveWalker` at `n = 5`. -/
theorem fiveWalker_none : ∀ S : Finset P, S.card = 5 → IsValid S → IsWaiting S →
    numClasses S = 1 → fiveWalker S = ∅ := by
  intro S _ hS _ h1
  classical
  have hnumF : numClasses (footSet S) = 1 := by rw [sro_numClasses_footSet hS]; exact h1
  have hw : walkersOnSEC5 (footSet S) = ∅ := by
    have hna : ∀ T : Finset P, T.card = 5 → numClasses T = 1 → ¬ IsAperiodic T :=
      fun T hT h => fwo_not_aperiodic_of_one_class (by omega) h
    have hws : walkersOnSEC (footSet S) = ∅ := by
      unfold walkersOnSEC
      rw [ite_eq_left (by omega)]
    unfold walkersOnSEC5
    rw [ite_eq_right (fun h => hna _ h.1 hnumF h.2.1), ite_eq_right (fun h => hna _ h.1 hnumF h.2.1.1)]
    exact hws
  show S.filter (fun x => foot S x ∈ walkersOnSEC5 (footSet S)) = ∅
  rw [hw]
  simp

end MobilityMatters.Survey.UniformCircleFormation.AsyncCircle
