module

public import MobilityMatters.Assemble.DynamicRingCaseOpposite

@[expose] public section

/-! # Coverage by the decision time for the known-bound dynamic ring

Assembly of `KnownNDecisionCoverage` for `knownNAlgorithm` (Di Luna et al.,
two agents, known upper bound `N`, decision time `3N - 6`). The four cases are
split on the two private orientations and on the two starts:

* Case A, co-located start, opposite orientations:
  `knownN_colocated_opposite_coverage` (DynamicRingOpposingProgress);
* Case B, separated start, opposite orientations: `caseB_coverage`
  (DynamicRingCaseOpposite);
* Case C, co-located start, same orientation: `caseC_coverage`
  (DynamicRingCaseSame);
* Case D, separated start, same orientation: `caseD_coverage`
  (DynamicRingCaseSame).

Every start, private orientation, bound slack, edge-deletion schedule and legal
port arbitration is covered: the statement `KnownNDecisionCoverage` is the
unchanged one of `DynamicRingCoverage`. -/

namespace MobilityMatters.Assemble.DynamicRing

/-- The decision time is at least the time `R - 1` used by Case A. -/
theorem decision_time_ge (n sl : ℕ) : n + 2 ≤ 3 * (n + 3 + sl) - 6 := by
  omega

/-- Cases A and B, with the agent of reference orientation named `i`. -/
theorem knownN_opposite_coverage (w : World) (h : w.team = knownNAlgorithm.k)
    (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)
    (i j : Fin 2) (hij : i ≠ j)
    (hri : w.reversed i.val = false) (hrj : w.reversed j.val = true) (v : Fin (w.n + 3)) :
    ∃ t ≤ 3 * (w.n + 3 + w.boundSlack) - 6,
      ∃ k, (run knownNAlgorithm w h schedule arbs t).pos k = v := by
  by_cases hst : (run knownNAlgorithm w h schedule arbs 0).pos i =
      (run knownNAlgorithm w h schedule arbs 0).pos j
  · -- Case A
    obtain ⟨t, ht, k, hk⟩ :=
      knownN_colocated_opposite_coverage w h schedule arbs i j hij hst hri hrj v
    exact ⟨t, le_trans ht (decision_time_ge w.n w.boundSlack), k, hk⟩
  · -- Case B
    exact caseB_coverage w h schedule arbs i j hij hst hri hrj v

/-- **Coverage by the decision time.** For the two-agent known-bound program on a
1-interval-connected dynamic ring, every node is visited by configuration `3N - 6`,
for every world (start, private orientations, bound slack), every edge-deletion
schedule and every legal port-arbitration schedule. -/
theorem knownN_decisionCoverage : KnownNDecisionCoverage := by
  intro w h schedule arbs v
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  by_cases hor : w.reversed (0 : Fin 2).val = w.reversed (1 : Fin 2).val
  · by_cases hst : (run knownNAlgorithm w h schedule arbs 0).pos (0 : Fin 2) =
        (run knownNAlgorithm w h schedule arbs 0).pos (1 : Fin 2)
    · -- Case C
      exact caseC_coverage w h schedule arbs 0 1 h01 hst hor v
    · -- Case D
      exact caseD_coverage w h schedule arbs 0 1 h01 hst hor v
  · cases h0 : w.reversed (0 : Fin 2).val
    · have h1 : w.reversed (1 : Fin 2).val = true := by
        rw [h0] at hor
        cases h1 : w.reversed (1 : Fin 2).val
        · exact absurd h1.symm hor
        · rfl
      exact knownN_opposite_coverage w h schedule arbs 0 1 h01 h0 h1 v
    · have h1 : w.reversed (1 : Fin 2).val = false := by
        rw [h0] at hor
        cases h1 : w.reversed (1 : Fin 2).val
        · rfl
        · exact absurd h1.symm hor
      exact knownN_opposite_coverage w h schedule arbs 1 0 (Ne.symm h01) h1 h0 v

/-- The resulting uniform bound: covered and stopped by configuration `3N - 6 + 1`. -/
theorem knownN_uniformBound (w : World) :
    UniformBound knownNAlgorithm w (3 * (w.n + 3 + w.boundSlack) - 6 + 1) :=
  knownN_uniformBound_of_decisionCoverage knownN_decisionCoverage w

theorem knownN_solves (w : World) : Solves knownNAlgorithm w :=
  knownN_solves_of_decisionCoverage knownN_decisionCoverage w

end MobilityMatters.Assemble.DynamicRing
