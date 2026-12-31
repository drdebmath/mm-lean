module

public import MobilityMatters.Formalization.TeamFromInstance.Complexity

@[expose] public section

/-!
# The team from the instance: `NeedsAgentsWorstOn` (task #49, step 2a, 16 Nov 2026)

New small file (a new shape goes into a new file, never into the core).  `NeedsAgentsWorst`
restricted to a class `P` of instances (APPROVAL #49, D3): every instance it speaks of, the
adversary's witness `w'` included, is in `P`.  With `P` everywhere true it is `NeedsAgentsWorst`
(`needsAgentsWorstOn_true_iff`).

| source | Lean | status |
|---|---|---|
| shape for "at least `f` agents in the worst case over the instances of a class" | `NeedsAgentsWorstOn` | DEFINED |
| `P = True` gives `NeedsAgentsWorst` | `needsAgentsWorstOn_true_iff` | PROVED |
-/

namespace MobilityMatters.Formalization

/-- **"At least `f` agents, in the worst case over the instances of a size in the class `P`"**
(task #49, D3).  `NeedsAgentsWorst` with every instance -- the one that shows that a team below
`f` exists and the adversary's witness `w'` -- restricted to `P`: for every `N` there is a size
`n ≥ N` with an admitted instance in `P` whose team is below `f`, and every team below `f` that
the family admits at size `n` in `P` has an admitted instance of size `n`, of that team and in
`P`, on which every program fails. -/
def NeedsAgentsWorstOn (M : Model) (P : M.World → Prop) (f : M.World → ℕ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    (∃ w : M.World, M.size w = n ∧ P w ∧ (∀ u, M.admits u w) ∧ M.team w < f w) ∧
    ∀ w : M.World, M.size w = n → P w → (∀ u, M.admits u w) → M.team w < f w →
      ∃ w' : M.World, M.size w' = n ∧ P w' ∧ M.team w' = M.team w ∧ (∀ u, M.admits u w') ∧
        ∀ u, ¬ M.Solves u w'

/-- On the class of all instances, `NeedsAgentsWorstOn` is `NeedsAgentsWorst`. -/
theorem needsAgentsWorstOn_true_iff (M : Model) (f : M.World → ℕ) :
    NeedsAgentsWorstOn M (fun _ => True) f ↔ NeedsAgentsWorst M f := by
  unfold NeedsAgentsWorstOn NeedsAgentsWorst
  constructor
  · intro h N
    obtain ⟨n, hn, ⟨w, hw, -, ha, ht⟩, hall⟩ := h N
    refine ⟨n, hn, ⟨w, hw, ha, ht⟩, fun w hw ha ht => ?_⟩
    obtain ⟨w', h1, -, h2, h3, h4⟩ := hall w hw trivial ha ht
    exact ⟨w', h1, h2, h3, h4⟩
  · intro h N
    obtain ⟨n, hn, ⟨w, hw, ha, ht⟩, hall⟩ := h N
    refine ⟨n, hn, ⟨w, hw, trivial, ha, ht⟩, fun w hw _ ha ht => ?_⟩
    obtain ⟨w', h1, h2, h3, h4⟩ := hall w hw ha ht
    exact ⟨w', h1, trivial, h2, h3, h4⟩

end MobilityMatters.Formalization
