module

public import MobilityMatters.Survey.KGrouping.Goal

@[expose] public section

/-!
# The groups are formed from a time on (`k-grouping`)

The notion of time shared by the hand-written models of `k-grouping/randomized-ssync`
(`RandomizedSsyncModel.lean`, hub task #6830) and `k-grouping/equal-groups`
(`EqualGroupsModel.lean`, hub task #6837).  The definition was moved here from
`RandomizedSsyncModel.lean` without change; it keeps its name and namespace.  The first model reads
`T` as a round, the second as a time of an event run.

| source | Lean name | status |
|---|---|---|
| [Efrima2009Partition] p. 1357, the time `t_ε`, at `ε = min (η, half the least start distance)` | `FormedFrom` | DEFINITION |
-/

namespace MobilityMatters.Survey.KGrouping.RandomizedSsyncModel

open MobilityMatters.Plane

/-- **The groups are formed from round `T` on** (p. 1357, the time `t_ε`): one split with the
sizes of the goal and one `η > 0` such that from round `T` on correct robots of one group are
within `ε` and those of different groups more than `2 η` apart. Here `ε` is the smaller of `η` and
half the least distance between two robots at the start. -/
def FormedFrom {n : ℕ} (k m : ℕ) (C : Finset (Fin n)) (s : Config n) (c : ℕ → Config n)
    (T : ℕ) : Prop :=
  ∃ η > 0, ∃ g : Fin n → Fin k,
    (∀ j : Fin k, m - (n - C.card) ≤ (group g j ∩ C).card ∧ (group g j ∩ C).card ≤ m) ∧
    ∀ t ≥ T, ∀ i ∈ C, ∀ i' ∈ C,
      (g i = g i' → dist (c t i) (c t i') < η ∧
        ∀ a b, a ≠ b → 2 * dist (c t i) (c t i') < dist (s a) (s b)) ∧
      (g i ≠ g i' → 2 * η < dist (c t i) (c t i'))

end MobilityMatters.Survey.KGrouping.RandomizedSsyncModel
