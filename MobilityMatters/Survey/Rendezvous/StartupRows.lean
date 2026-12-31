module

public import MobilityMatters.Survey.Rendezvous.LabelledStartup
public import MobilityMatters.Survey.Rendezvous.LabelledTreesStartup
public import MobilityMatters.Formalization.Bound.Rendezvous.Labelled
public import MobilityMatters.Formalization.Bound.Rendezvous.LabelledTrees

@[expose] public section

/-!
# The bound rows of labelled rendezvous with agents that appear at their start round (hub task #7305)

The bound statements of the generated ledger, from the proofs of `LabelledStartup.lean` and
`LabelledTreesStartup.lean`.

| Source | Lean name | Status |
|---|---|---|
| [Dessmark2006Deterministic] Theorem 2.2 | `obligation_Dessmark2006Deterministic_labelled_trees_0` | PROVED |
| [Dessmark2006Deterministic] Theorems 2.2, 2.3 | `obligation_optimal_time_labelled_trees` | PROVED |
| [Pattanayak2026Rendezvous] Theorem 1.3 | `obligation_Pattanayak2026Rendezvous_labelled_3` | PROVED, by a variant of the source's algorithm |
| [Dessmark2006Deterministic] Theorem 4.3, the time, without its term in the delay (stronger) | `obligation_Dessmark2006Deterministic_labelled_0` | PROVED, from the row above; the algorithm is that of [Pattanayak2026Rendezvous] |
| [Dessmark2006Deterministic] Theorem 4.3 for the algorithm of the source | none | NOT FORMALISED |
-/

namespace MobilityMatters.Survey.Rendezvous.StartupRows

/-- [Dessmark2006Deterministic] Theorem 2.2, at the bound model. -/
theorem obligation_Dessmark2006Deterministic_labelled_trees_0 :
    Claims.rendezvous.obligation_Dessmark2006Deterministic_labelled_trees_0_at_model :=
  LabelledTreesStartup.obligation_Dessmark2006Deterministic_labelled_trees_0_startup

/-- [Dessmark2006Deterministic]: time `Θ(n + log λ)`, at the bound model. -/
theorem obligation_optimal_time_labelled_trees :
    Claims.rendezvous.obligation_optimal_time_labelled_trees_at_model :=
  LabelledTreesStartup.obligation_optimal_time_labelled_trees_startup

/-- [Pattanayak2026Rendezvous] Theorem 1.3, at the bound model. -/
theorem obligation_Pattanayak2026Rendezvous_labelled_3 :
    Claims.rendezvous.obligation_Pattanayak2026Rendezvous_labelled_3_at_model :=
  LabelledStartup.obligation_Pattanayak2026Rendezvous_labelled_3_startup

/-- [Dessmark2006Deterministic] Theorem 4.3, the time `O(n¹⁰ log² n log λ)` for every delay, at the bound model: it
follows from the smaller bound `O(n⁴ log n + n² log λ)` of [Pattanayak2026Rendezvous]. -/
theorem obligation_Dessmark2006Deterministic_labelled_0 :
    Claims.rendezvous.obligation_Dessmark2006Deterministic_labelled_0_at_model := by
  obtain ⟨alg, C, hw, h1, h2, ⟨⟨c, ht⟩, hb⟩, hs⟩ := obligation_Pattanayak2026Rendezvous_labelled_3
  refine ⟨alg, C, hw, h1, h2, ⟨⟨2 * c, fun w h => (ht w h).trans ?_⟩, hb⟩, hs⟩
  have key : ∀ n a b : ℕ, n ^ 4 * a + n ^ 2 * (b + 1) ≤ 2 * (n ^ 10 * (a + 1) ^ 2 * (b + 1)) := fun n a b => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have p4 : n ^ 4 ≤ n ^ 10 := Nat.pow_le_pow_right hn (by norm_num)
    have p2 : n ^ 2 ≤ n ^ 10 := Nat.pow_le_pow_right hn (by norm_num)
    have q1 : a ≤ (a + 1) ^ 2 * (b + 1) := by nlinarith [Nat.zero_le (a * b), Nat.zero_le (a ^ 2 * b)]
    have q2 : b + 1 ≤ (a + 1) ^ 2 * (b + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    have r1 := Nat.mul_le_mul p4 q1
    have r2 := Nat.mul_le_mul p2 q2
    rw [Nat.mul_assoc]
    omega
  have := Nat.mul_le_mul_left c (key (LabelledStartup.model_labelled_startup.size w)
    (Nat.log2 (LabelledStartup.model_labelled_startup.size w)) (Nat.log2 (LabelledStartup.model_labelled_startup.minLabel w)))
  calc _ ≤ c * (2 * (LabelledStartup.model_labelled_startup.size w ^ 10 *
        (Nat.log2 (LabelledStartup.model_labelled_startup.size w) + 1) ^ 2 *
        (Nat.log2 (LabelledStartup.model_labelled_startup.minLabel w) + 1))) + c := Nat.add_le_add_right this c
    _ ≤ _ := by
      beta_reduce
      rw [← Nat.mul_assoc, Nat.mul_comm c 2]
      omega

end MobilityMatters.Survey.Rendezvous.StartupRows
