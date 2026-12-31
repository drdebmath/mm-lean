module

public import MobilityMatters.Survey.LinearSearch
public import MobilityMatters.Formalization.Claims.LinearSearch.LineByzantine

@[expose] public section

/-!
# The models of `LinearSearch` for the variant `LineByzantine`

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
line, Byzantine faults": `k` robots on the line, of which up to `f` may lie about the
target; the robots know where the target is when more than `f` of them report the same
position (a correct robot never reports a false position, so such a report is the truth);
the measure is the competitive ratio. -/
noncomputable def byzantineModel (k f : ℕ) : Model where
  assumptions := Claims.linear_search.assumptions_line_byzantine
  World := {x : ℝ // 1 ≤ |x|} × {F : Finset (Fin k) // F.card ≤ f}
  Algo := CrashStrategy k
  goal A w := ∃ t, 0 ≤ t ∧ ∃ y,
    (Finset.filter (fun i => A.r w.1.1 i t = some y) Finset.univ).card > w.2.1.card
  Solves A w := Causal A.γ ∧
    (∀ i, SpeedBounded 1 (A.γ w.1.1 i) ∧ A.γ w.1.1 i 0 = 0) ∧
    (∀ i ∉ w.2.1, Reliable (A.γ w.1.1) w.1.1 (A.r w.1.1) i) ∧
    ∃ t, 0 ≤ t ∧ t ≤ (byzantineRatio k f A) * |w.1.1| ∧
      ∃ y, (Finset.filter (fun i => A.r w.1.1 i t = some y) Finset.univ).card > w.2.1.card
  team _ := k
  size _ := 0
  edges _ := 0
  degree _ := 0
  agents _ := k
  colours _ := 0
  bits _ _ := 0
  time A _ := byzantineRatio k f A

/-- **The model of the variant "`k` robots on a line, Byzantine faults"** of the survey,
with `k = 3` robots and `f = 1` Byzantine robot: this is the case the survey records as
open (`B(3,1)`). -/
noncomputable def model_line_byzantine : Model := byzantineModel 3 1

/-- **The survey's result for the variant "`k` robots on a line, Byzantine faults"**, in the
case of three robots and one Byzantine robot: an honest team finds the target within nine
times its distance.  The survey's own bound for this case is about `7.437`
[Czyzowicz2021NearMajority] and the optimal ratio `B(3,1) ≈ 5.23` is open; the bound proved
here is the one of the plain doubling strategy, which needs no Byzantine machinery.

Not a survey row since 23 Nov 2026: the [Czyzowicz2021Byzantine] row is NOT STATED (hub task
278, engine finding SE-search-cert); this is the weak `Claim … finite` fact only. -/
theorem honest_triple_line_byzantine :
    Claim model_line_byzantine Bound.finite Bound.finite Bound.finite Bound.finite := by
  refine ⟨tripleDoublingStrategy, ?_, ?_, ?_, ?_, ⟨(unitTarget, noFaulty 3 1), trivial⟩, ?_⟩
  · trivial
  · trivial
  · trivial
  · trivial
  · intro w _
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e e' t _ _ i s _
      rfl
    · intro i
      exact ⟨triple_speed i w.1.1, triple_start i w.1.1⟩
    · intro i hi
      exact triple_reliable i w.1.1
    · obtain ⟨t, ht0, ht1, ht2⟩ :=
        byzantineRatio_spec triple_ratio_exists w.1.1 w.2.1 w.1.2 w.2.2
      refine ⟨t, ht0, ht1, ?_⟩
      obtain ⟨y, hy⟩ := ht2
      refine ⟨y, ?_⟩
      -- the majority of the reports is the truth: a correct robot reports only the target
      have hcard : w.2.1.card ≤ 1 := w.2.2
      omega

end MobilityMatters.Survey.LinearSearch
