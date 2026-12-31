module

public import MobilityMatters.Survey.LinearSearch
public import MobilityMatters.Formalization.Claims.LinearSearch.LineCrash

@[expose] public section

/-!
# The models of `LinearSearch` for the variant `LineCrash`

Moved on 13 Nov 2026 from `MobilityMatters/Survey/LinearSearch.lean`, verbatim and in the same namespaces (the full
names are unchanged): the declarations that read the generated claims, so that a change
of a statement no longer rebuilds what imports `LinearSearch.lean` (`scripts/split_claims_readers.py`).
-/

namespace MobilityMatters.Survey.LinearSearch

set_option linter.unusedVariables false
open Classical
open MobilityMatters.Search
open MobilityMatters.Specs
open MobilityMatters.Problems
open MobilityMatters.Formalization

/-- **The model of the linear-search family** for the survey's variant "`k` robots on a
line, `f` crash faults": `k` robots on the line, of which up to `f` may fail to report the
target; the measure is the competitive ratio, that is, the worst case, over the position
of the target and over the set of faulty robots, of the time until a *reliable* robot
reports the target, divided by the distance to the target. -/
noncomputable def crashModel (k f : ℕ) : Model where
  assumptions := Claims.linear_search.assumptions_line_crash
  World := {x : ℝ // 1 ≤ |x|} × {F : Finset (Fin k) // F.card ≤ f}
  Algo := CrashStrategy k
  goal A w := ∃ t, 0 ≤ t ∧ ∃ i, A.r w.1.1 i t = some w.1.1
  Solves A w := Causal A.γ ∧
    (∀ i, SpeedBounded 1 (A.γ w.1.1 i) ∧ A.γ w.1.1 i 0 = 0) ∧
    (∀ i ∉ w.2.1, Reliable (A.γ w.1.1) w.1.1 (A.r w.1.1) i) ∧
    ∃ t, 0 ≤ t ∧ t ≤ (crashRatio k f A) * |w.1.1| ∧ ∃ i ∉ w.2.1, A.r w.1.1 i t = some w.1.1
  team _ := k
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := k
  colours _ := 0
  bits _ _ := 0
  time A _ := crashRatio k f A

/-- **The model of the variant "`k` robots on a line, `f` crash faults"** of the survey,
with `k = 4` robots and `f = 1` crash fault: with `k ≥ 2f+2` robots the ratio is 1
[Kupavskii2018Lower], and four robots and one fault is the smallest such case. -/
noncomputable def model_line_crash : Model := crashModel 4 1

/-- **The survey's result for the variant "`k` robots on a line, `f` crash faults"**
[Czyzowicz2019FaultyLine]: with `k` robots of which `f` may fail to report the target, the
optimal competitive ratio is `2 ρ^ρ/(ρ-1)^(ρ-1)+1` with `ρ = 2(f+1)/k` for `k < 2(f+1)`,
and 1 for `k ≥ 2f+2` [Kupavskii2018Lower].

What is proved here is the survey's own remark that the ratio is 1 when `k ≥ 2f+2`, in the
case of four robots with one crash fault: two robots go to the right and two to the left,
so that a reliable robot always reports the target within time `|x|`
(`fourWay_ratio`).  The survey's *general* value is **not** proved: the proportional
schedules of [Czyzowicz2019FaultyLine] and the adversary argument of [Kupavskii2018Lower]
are not formalised. -/
-- The generated statement before 12 Nov 2026 (G7): the measure unconstrained.  The restored
-- statement (`2ρ^ρ/(ρ-1)^{ρ-1} + 1`, `ρ = 4/k`, teams `k = 2, 3`) is not proved.
theorem obligation_Czyzowicz2019FaultyLine_line_crash_0_weakened :
    Claim model_line_crash Bound.finite Bound.finite Bound.finite Bound.finite := by
  refine ⟨fourWayStrategy, ?_, ?_, ?_, ?_, ⟨(unitTarget, noFaulty 4 1), trivial⟩, ?_⟩
  · trivial
  · trivial
  · trivial
  · trivial
  · intro w _
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- causality: the trajectories do not depend on the target
      intro e e' t _ _ i s _
      rfl
    · intro i
      exact ⟨fourWay_speed i w.1.1, fourWay_start i w.1.1⟩
    · intro i hi
      exact fourWay_reliable i w.1.1
    · obtain ⟨t, ht0, ht1, ht2⟩ :=
        crashRatio_spec fourWay_ratio_exists w.1.1 w.2.1 w.1.2 w.2.2
      exact ⟨t, ht0, ht1, ht2⟩

end MobilityMatters.Survey.LinearSearch
