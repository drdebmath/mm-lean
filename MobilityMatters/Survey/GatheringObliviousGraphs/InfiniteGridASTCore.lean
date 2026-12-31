module

public import MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTEnd
public import MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTShrink
public import MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTTable

@[expose] public section

/-!
# Infinite grid, round robin: algorithm `A_ST` reaches the nice star in `O(Δ)` epochs

Source: [Cicerone2025Gathering] section 6.3 pp.20-23: Tasks 1-3 of algorithm `A_ST` (Task 1: a
`(1×n)`-configuration, `n ≥ 3`, or four occupied corners, enlarges `mbr(C)` once; Task 2: a robot
on a side farthest from an unoccupied corner moves inside, shrinking `mbr(C)` within one epoch;
Task 3: the `(3×2)`-configurations, Figure 9 p.21) and the first rules of Task 4; time
`O(n + m)` epochs (p.23), `m + n ≤ 2Δ + 2` (hub task 267, G1).  Subtask of #1155.

The target relation is `astT` (InfiniteGridASTRules, #1186): a shrink phase (#1187,
`shrink_reach`, a table configuration within `4 Δ k` rounds), a table phase (#1188, `table_reach`,
the nice star within `8 k` rounds; the table replaces Figure 9 and Task 1 and never forms two
adjacent nodes or three corners of a unit square), and the endgame moves of Task 4.  Constant
`C = 8`.  The `L¹` diameter of the start is `startSpread` (`gridGraph_dist`).

| Source | Lean name | Status |
| --- | --- | --- |
| Tasks 1-4 p.20-21, Theorem 5 p.21, time p.23 | `ast_core` | PROVED (via subtasks #1186, #1187, #1188, all sorry-free) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTCore

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTRun
open MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTEnd

/-- **[Cicerone2025Gathering] Theorem 5, up to the final epoch**: a symmetric, local target
relation with the endgame rules of Task 4 such that every round-robin run from a start not in
`U_ST` reaches one node or the nice star within `C Δ + C` epochs. -/
theorem ast_core : ∃ (T : Targets) (C : ℕ), Symmetric T ∧ Local T ∧ EndRules T ∧
    ∀ w : GInstance, notUST w → ∀ (π : Equiv.Perm (Fin w.k)) (pos : ℕ → Fin w.k → ℤ × ℤ),
      pos 0 = w.start → IsTRun T pos (rrAct π w.one_le) →
      ∃ t₀, t₀ ≤ (C * startSpread gridGraph w.start + C) * w.k ∧
        ((occupied (pos t₀)).card = 1 ∨ ∃ a b, DiagAdj a b ∧ occupied (pos t₀) = {a, b}) := by
  refine ⟨InfiniteGridASTRules.astT, 8, InfiniteGridASTRules.astT_symmetric,
    InfiniteGridASTRules.astT_local, InfiniteGridASTRules.astT_endRules, ?_⟩
  intro w hw π pos h0 hrun
  have hn : ∀ a ∈ occupied (pos 0), ∀ b ∈ occupied (pos 0),
      manhattan a b ≤ startSpread gridGraph w.start := by
    intro a ha b hb
    obtain ⟨i, rfl⟩ := mem_occupied.1 ha
    obtain ⟨j, rfl⟩ := mem_occupied.1 hb
    rw [← gridGraph_dist, h0]
    exact dist_le_startSpread gridGraph w.start i j
  rcases InfiniteGridASTRules.classify w hw with h | h | h | h
  · exact ⟨0, Nat.zero_le _, Or.inl (h0 ▸ h)⟩
  · exact ⟨0, Nat.zero_le _, Or.inr (h0 ▸ h)⟩
  · obtain ⟨t', -, ht', hs⟩ := InfiniteGridASTTable.table_reach π w.one_le pos hrun 0
      (h0 ▸ h)
    refine ⟨t', ?_, Or.inr hs⟩
    nlinarith
  · obtain ⟨t₁, -, ht₁, hT⟩ := InfiniteGridASTShrink.shrink_reach π w.one_le pos hrun 0 _
      (h0 ▸ h) hn
    obtain ⟨t', ht₁', ht', hs⟩ := InfiniteGridASTTable.table_reach π w.one_le pos hrun t₁
      hT
    refine ⟨t', ?_, Or.inr hs⟩
    nlinarith

end MobilityMatters.Survey.GatheringObliviousGraphs.InfiniteGridASTCore
