module

public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The team from the instance: Complexity

Split from `Formalization/TeamFromInstance.lean` on 12 Nov 2026; `TeamFromInstance.lean`
imports every part.  A new shape goes into a new small file, never into the core.
-/

namespace MobilityMatters.Formalization

/-! ## Agent lower bounds and agent optimality -/

/-- **"At least `k` agents are needed"**, read team by team: for no team `j < k` does an
algorithm meet the goal on every covered instance of team `j` (in the class `P`). -/
def NeedsAgents (M : Model) (k : ℕ) (c b t : Bound M.World)
    (P : M.World → Prop := fun _ => True) : Prop :=
  ∀ j < k, QuestionOnT M P (Bound.exact j) c b t

/-- **Non-vacuity of `NeedsAgents`**, by the rule of the library: every smaller team exists on
the class, and some algorithm meets the goal with `k`. -/
def NeedsAgents.Met (M : Model) (k : ℕ) (P : M.World → Prop) : Prop :=
  (∀ j < k, ∃ alg w, M.admits alg w ∧ M.teamAt alg w = j ∧ P w) ∧
  ∃ alg w, M.admits alg w ∧ M.teamAt alg w = k ∧ P w ∧ M.Solves alg w

/-- **In a resource model, the team-by-team reading is the uniform one**: an algorithm pins one
team. -/
theorem NeedsAgents_iff_atMost_of_fixed {M : Model} {k : ℕ} {c b t : Bound M.World}
    {P : M.World → Prop} (hfix : ∀ alg w, M.teamAt alg w = M.agents alg) (hk : 0 < k) :
    NeedsAgents M k c b t P ↔ QuestionOnT M P (Bound.atMost (fun _ => k - 1)) c b t := by
  constructor
  · rintro h ⟨alg, C, hm⟩
    obtain ⟨w₀, ⟨-, hT₀⟩, -⟩ := hm.1
    have hT₀' : M.agents alg ≤ k - 1 := (hfix alg w₀) ▸ hT₀
    refine h (M.agents alg) (by omega) ⟨alg, 0, hm.congr fun w => ?_⟩
    constructor
    · rintro ⟨⟨hw, -⟩, hp⟩
      exact ⟨⟨hw, show M.teamAt alg w = M.agents alg from hfix alg w⟩, hp⟩
    · rintro ⟨⟨hw, -⟩, hp⟩
      exact ⟨⟨hw, show M.teamAt alg w ≤ k - 1 from (hfix alg w).symm ▸ hT₀'⟩, hp⟩
  · rintro h j hj ⟨alg, C, hm⟩
    obtain ⟨w₀, ⟨-, hT₀⟩, -⟩ := hm.1
    have hT₀' : M.agents alg = j := (hfix alg w₀) ▸ hT₀
    refine h ⟨alg, 0, hm.congr fun w => ?_⟩
    constructor
    · rintro ⟨⟨hw, -⟩, hp⟩
      exact ⟨⟨hw, show M.teamAt alg w ≤ k - 1 by rw [hfix]; omega⟩, hp⟩
    · rintro ⟨⟨hw, -⟩, hp⟩
      exact ⟨⟨hw, show M.teamAt alg w = j by rw [hfix]; exact hT₀'⟩, hp⟩

/-- **"At least `f` agents, in the worst case over the instances of a size"** (6 Nov 2026,
`broadcast-agents`; `BROADCAST_WORST_CASE` of `scripts/formalize.py`).  For every `N` there is a
size `n ≥ N` with an admitted instance whose team is below `f`, and **every** team below `f` that
the family admits at size `n` has an admitted instance of size `n` and of that team on which
**every** program fails.  The instance -- the graph and the start -- is the adversary's: the
bound is the worst case over the graphs with `n` nodes (`n - 1` agents, attained by `K_n`), not a
bound on every graph, which the per-instance shape `∀ alg w, teamAt < f w → ¬ Solves` would say.
The bound `f` is a function of the size (the shape compares `f w` at one instance of each size).
Non-vacuity is the library's rule: some program meets the goal at the threshold. -/
def NeedsAgentsWorst (M : Model) (f : M.World → ℕ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    (∃ w : M.World, M.size w = n ∧ (∀ u, M.admits u w) ∧ M.team w < f w) ∧
    ∀ w : M.World, M.size w = n → (∀ u, M.admits u w) → M.team w < f w →
      ∃ w' : M.World, M.size w' = n ∧ M.team w' = M.team w ∧ (∀ u, M.admits u w') ∧
        ∀ u, ¬ M.Solves u w'

/-- **The agent complexity** (option A): the goal is met with the team `k`, and with no smaller
team. -/
def AgentComplexityIsT (M : Model) (k : ℕ) : Prop :=
  ClaimT M (Bound.exact k) .finite .finite .finite ∧ NeedsAgents M k .finite .finite .finite

/-- **The colour complexity** (option A), on the team class `a`: one program with at most `c`
colours meets the goal on the class, and every program that meets it uses at least `c` colours on
some covered instance.  In an input model with `a = finite` this is the survey's reading: one
palette for every team.  A per-team result is the same shape with `a := Bound.exact k`. -/
def ColourComplexityIsT (M : Model) (c : ℕ) (a : Bound M.World := .finite) : Prop :=
  ClaimT M a (Bound.atMost (fun _ => c)) .finite .finite ∧
  ∀ (alg : M.Algo) (C : ℕ), (∃ w, Covers M a C alg w) →
    (∀ w, Covers M a C alg w → M.Solves alg w) →
    ∃ w, Covers M a C alg w ∧ c ≤ M.coloursAt alg w

end MobilityMatters.Formalization
