module

public import MobilityMatters.Survey.ObliviousExploration.Rows.RingRemaining.FlocchiniTeams.Rules

@[expose] public section

/-!
# Shared helper: summing the moves of a list by node

Shared by `ExploreCover` (`exc_sum`) and `TowersRound` (`tcr_sum`); it replaces two identical
proofs (`exc_sum_filter`, `tcr_sum_filter`).

| Item | Lean | Status |
|---|---|---|
| summing the moves of a list by source or target node | `exc_sum_filter` | PROVED |
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-- Summing the moves of a list by target (or source) node: each move with `f q < n` is counted
once, so the counts over the nodes `0, …, n - 1` add up to the length of the list. -/
theorem exc_sum_filter (n : ℕ) (f : ℕ × ℕ → ℕ) (L : List (ℕ × ℕ)) (hL : ∀ q ∈ L, f q < n) :
    ∑ z ∈ Finset.range n, (L.filter fun q => f q == z).length = L.length := by
  induction L with
  | nil => simp
  | cons q L ih =>
    have h1 : ∀ z, ((q :: L).filter fun q => f q == z).length =
        (if f q = z then 1 else 0) + (L.filter fun q => f q == z).length := by
      intro z
      rw [List.filter_cons]
      by_cases h : f q = z <;> simp [h, Nat.add_comm]
    rw [Finset.sum_congr rfl (fun z _ => h1 z), Finset.sum_add_distrib,
      ih (fun q' hq' => hL q' (List.mem_cons_of_mem _ hq')), Finset.sum_ite_eq]
    have := hL q (List.mem_cons_self ..)
    simp [Finset.mem_range, this, Nat.add_comm]

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams
