module

public import MobilityMatters.Survey.BfsAgents.Dispersed.Phases

@[expose] public section

/-!
# bfs-agents: a finite infimum of a multiset in `WithTop ℕ` is attained

Shared order fact, used by the degree-BFS and level-BFS proofs (`dsl_inf_mem` in
`DegBfsStepLev`, `sd_inf_mem` in `LevelBfsSound`), which are now one-line applications.
Factored out by hub task 5098 (cleanup). Pure `Multiset` lemma; imports only `Dispersed.Phases`
(below both callers) for its Mathlib order and multiset API. No survey claim.

| source | Lean name | status |
|---|---|---|
| order fact (least element of a finite multiset) | `BfsAgents.Shared.withTop_inf_mem` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.Shared

/-- If the infimum of a multiset in `WithTop ℕ` equals the finite value `k`, then `k` is a
member of the multiset (an empty multiset has infimum `⊤ ≠ k`). -/
theorem withTop_inf_mem (s : Multiset (WithTop ℕ)) (k : ℕ) (h : s.inf = (k : WithTop ℕ)) :
    (k : WithTop ℕ) ∈ s := by
  induction s using Multiset.induction_on with
  | empty => simp at h
  | cons a s ih =>
    rw [Multiset.inf_cons] at h
    rcases le_total a s.inf with h' | h'
    · rw [inf_eq_left.2 h'] at h
      rw [← h]; exact Multiset.mem_cons_self _ _
    · rw [inf_eq_right.2 h'] at h
      exact Multiset.mem_cons_of_mem (ih h)

end MobilityMatters.Survey.BfsAgents.Shared
