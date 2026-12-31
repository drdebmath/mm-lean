module

public import MobilityMatters.Theorems.UniversalExploration.Definitions
public import MobilityMatters.Theorems.UniversalExploration.CoverBound
public import MobilityMatters.Theorems.UniversalExploration.UnionBound

@[expose] public section

/-! # Universal exploration sequences for connected port-labelled graphs

For each size bound `N`, one sequence visits every node from every start in every compatible
connected graph with at most `N` nodes. Each instruction is read modulo the current degree.
[Aleliunas1979Random, Thm. 8] treats fixed-degree regular graphs. Here the counting argument
allows degrees to vary, and padding with zeros preserves every visiting prefix.

| Source | Lean name | Status |
|---|---|---|
| [Aleliunas1979Random], Thm. 4, p. 219, cover bound in counting form | `KowalskiUXSCover.cover_count` | PROVED |
| [Aleliunas1979Random], Thm. 8, pp. 220–221, union bound adapted to varying degrees | `KowalskiUXSUnion.short_uxs_of_cover` | PROVED |
| Combining the two bounds for length at most `C * (N + 1)^6` | `exists_short_uxs` | PROVED |
| Padding to length exactly `C * (N + 1)^6` | `exists_uxs` | PROVED |
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.KowalskiUXS

open MobilityMatters.Survey.Rendezvous.Rows.KowalskiDefs

/-- Short universal exploration sequences from the cover bound and the union bound. -/
theorem exists_short_uxs : ∃ C : ℕ, 1 ≤ C ∧ ∀ N : ℕ, ∃ u : List ℕ, u.length ≤ C * (N + 1) ^ 6 ∧
    ∀ {V : Type} [Fintype V] {D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph V D)
      (H : SimpleGraph V),
      (∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) → H.Connected →
      Fintype.card V ≤ N → ∀ s v : V, ∃ j ≤ u.length, DelayRows.follow G s (u.take j) = v :=
  KowalskiUXSUnion.short_uxs_of_cover
    (fun G H hH hc L hL r s => KowalskiUXSCover.cover_count G H hH hc L hL r s)

/-- **Universal exploration sequences of polynomial length exist.** -/
theorem exists_uxs : ∃ (U : ℕ → List ℕ) (C : ℕ), IsUXS U C := by
  obtain ⟨C, hC, h⟩ := exists_short_uxs
  choose u hlen hcov using h
  refine ⟨fun N => u N ++ List.replicate (C * (N + 1) ^ 6 - (u N).length) 0, C, hC, ?_, ?_⟩
  · intro N
    beta_reduce
    rw [List.length_append, List.length_replicate]
    exact Nat.add_sub_cancel' (hlen N)
  · intro N V _ D G H hH hc hN s v
    obtain ⟨j, hj, hf⟩ := hcov N G H hH hc hN s v
    refine ⟨j, ?_, ?_⟩
    · beta_reduce
      rw [List.length_append]
      exact hj.trans (Nat.le_add_right _ _)
    · beta_reduce
      rw [List.take_append_of_le_length hj]
      exact hf

end MobilityMatters.Survey.Rendezvous.Rows.KowalskiUXS
