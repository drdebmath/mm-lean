module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules

@[expose] public section

/-!
# Shared list lemmas: transitivity of `lexLe` and `takeWhile` membership

Shared helper of hub task 6776, factored out of identical proofs (`LeaderBorderB1.lexLe_trans`,
`LeaderBorderB1.takeWhile_get` in SetUpB1Leader; `b1s_lexLe_trans`, `b1s_takeWhile_get` in
SetUpB1Sym; credit stays with those files, whose old names are thin applications).
[Flocchini2013Ring] Algorithmica 65(3) 2013, Section 3.2 (views compared lexicographically).

| Item | Lean | Status |
|---|---|---|
| `lexLe` is transitive | `lexLe_trans_common` | PROVED |
| entries of a `takeWhile` prefix satisfy the predicate | `takeWhile_get_common` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-- Transitivity of the boolean lexicographic order `lexLe` on lists of naturals. -/
theorem lexLe_trans_common : ∀ l m p : List ℕ, lexLe l m = true → lexLe m p = true →
    lexLe l p = true
  | [], _, _, _, _ => by simp [lexLe]
  | _ :: _, [], _, h, _ => by simp [lexLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [lexLe] at h
  | a :: l, b :: m, c :: p, h1, h2 => by
    simp only [lexLe, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
      at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (by omega)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, lexLe_trans_common l m p h1 h2⟩

/-- Every entry of the `takeWhile p` prefix of `l` exists in `l` and satisfies `p`. -/
theorem takeWhile_get_common (p : ℕ → Bool) : ∀ (l : List ℕ) (i : ℕ), i < (l.takeWhile p).length →
    ∃ x, l[i]? = some x ∧ p x = true
  | [], i, h => by simp at h
  | a :: l, i, h => by
    by_cases ha : p a = true
    · rw [List.takeWhile_cons_of_pos ha] at h
      cases i with
      | zero => exact ⟨a, rfl, ha⟩
      | succ i =>
        obtain ⟨x, hx, hpx⟩ := takeWhile_get_common p l i (by simpa using h)
        exact ⟨x, by simpa using hx, hpx⟩
    · rw [List.takeWhile_cons_of_neg ha] at h
      simp at h

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
