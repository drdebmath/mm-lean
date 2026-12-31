module

public import MobilityMatters.Survey.BfsAgents.Dispersed.DegBfsDefs

@[expose] public section

/-!
# bfs-agents / dispersed: the time bounds of the BFS with a cutoff (subtask of hub task 3007)

Proves `DegBfsExists` (Phases.lean) from `CoreBfsSpec` (DegBfsDefs.lean) by arithmetic:
admitted graphs are connected, so either `n = 1` or there is no edge (`m log n = 0`), or
`diam ≥ 1` and `D ≥ 1`, and then `(diam+1)(D+1) ≤ 4 diam·D`.
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Admitted instances have a connected graph. -/
theorem admitted_connected (w : GraphAgentInstance) (hw : Admitted w) : w.H.Connected :=
  hw.1.2.2.2.2.2.1

/-- If the degree bound is `0` or the diameter is `0`, then `m log n = 0`. -/
theorem edgesLog_eq_zero (w : GraphAgentInstance) (hw : Admitted w)
    (h : graphDiameter w.H = 0 ∨ w.D = 0) :
    instanceEdges w * Nat.log2 (instanceSize w) = 0 := by
  rcases h with h | h
  · have hc := admitted_connected w hw
    have := hc.nonempty
    have : Subsingleton (Fin w.n) := by
      rcases SimpleGraph.diam_eq_zero.mp h with h' | h'
      · exact absurd h' ((SimpleGraph.connected_iff_ediam_ne_top).mp hc)
      · exact h'
    have hn : w.n ≤ 1 := by
      by_contra hn
      have := this.elim (⟨0, by omega⟩ : Fin w.n) ⟨1, by omega⟩
      simp [Fin.ext_iff] at this
    have : Nat.log2 (instanceSize w) = 0 := by
      unfold instanceSize
      rw [Nat.log2_eq_log_two]
      exact Nat.log_of_lt (by omega)
    rw [this, Nat.mul_zero]
  · have hbot : ∀ u v, ¬ w.H.Adj u v := by
      intro u v huv
      obtain ⟨p, -, -⟩ := (w.compat u v).mp huv
      exact absurd p.isLt (by omega)
    have : instanceEdges w = 0 := by
      unfold instanceEdges
      let _ := w.hAdj
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro e he
      induction e using Sym2.ind with
      | h u v => exact hbot u v ((SimpleGraph.mem_edgeFinset).mp he)
    rw [this, Nat.zero_mul]

/-- The arithmetic of the wrapper. -/
theorem core_arith (C T a d M : ℕ) (hT : T ≤ C * M + C) (hz : a = 0 ∨ d = 0 → M = 0)
    (h : T ≤ C * ((a + 1) * (d + 1)) ∨ M ≤ C * ((a + 1) * (d + 1))) :
    T ≤ (4 * C * C + 4 * C + 4) * min (a * d) M + (4 * C * C + 4 * C + 4) := by
  by_cases hM : M = 0
  · subst hM
    simp only [Nat.mul_zero, Nat.zero_add, Nat.min_zero] at hT ⊢
    nlinarith
  · have ha : 1 ≤ a := by rcases Nat.eq_zero_or_pos a with h0 | h0 <;> [exact absurd (hz (.inl h0)) hM; omega]
    have hd : 1 ≤ d := by rcases Nat.eq_zero_or_pos d with h0 | h0 <;> [exact absurd (hz (.inr h0)) hM; omega]
    have key : (a + 1) * (d + 1) ≤ 4 * (a * d) := by nlinarith
    rcases le_total (a * d) M with hm | hm
    · rw [min_eq_left hm]
      rcases h with h | h
      · have : C * ((a + 1) * (d + 1)) ≤ C * (4 * (a * d)) := Nat.mul_le_mul_left _ key
        nlinarith
      · have h1 : M ≤ C * (4 * (a * d)) := h.trans (Nat.mul_le_mul_left _ key)
        have h2 : C * M ≤ C * (C * (4 * (a * d))) := Nat.mul_le_mul_left _ h1
        nlinarith
    · rw [min_eq_right hm]
      nlinarith

/-- The arithmetic of the failure bound. -/
theorem core_arith2 (C a d M : ℕ) (hz : a = 0 ∨ d = 0 → M = 0)
    (h : M ≤ C * ((a + 1) * (d + 1))) :
    M ≤ (4 * C * C + 4 * C + 4) * (a * d) + (4 * C * C + 4 * C + 4) := by
  by_cases hM : M = 0
  · omega
  · have ha : 1 ≤ a := by rcases Nat.eq_zero_or_pos a with h0 | h0 <;> [exact absurd (hz (.inl h0)) hM; omega]
    have hd : 1 ≤ d := by rcases Nat.eq_zero_or_pos d with h0 | h0 <;> [exact absurd (hz (.inr h0)) hM; omega]
    have key : (a + 1) * (d + 1) ≤ 4 * (a * d) := by nlinarith
    have : C * ((a + 1) * (d + 1)) ≤ C * (4 * (a * d)) := Nat.mul_le_mul_left _ key
    nlinarith

/-- `CoreBfsSpec` gives `DegBfsExists`: the bounds `C m log n + C` and `C (diam+1)(D+1)` give
`C' min(diam·D, m log n) + C'`. -/
theorem degBfs_of_core (h : CoreBfsSpec) : DegBfsExists := by
  obtain ⟨step, out, done, back, C, hC⟩ := h
  refine ⟨step, out, done, back, 4 * C * C + 4 * C + 4, fun w hw info hinfo => ?_⟩
  have hz : graphDiameter w.H = 0 ∨ w.D = 0 →
      instanceEdges w * Nat.log2 (instanceSize w) = 0 := edgesLog_eq_zero w hw
  have hB : C * Nat.log2 w.n + C ≤ (4 * C * C + 4 * C + 4) * Nat.log2 w.n +
      (4 * C * C + 4 * C + 4) := by
    have : C ≤ 4 * C * C + 4 * C + 4 := by nlinarith
    exact Nat.add_le_add (Nat.mul_le_mul_right _ this) this
  obtain ⟨T, hT, hcase⟩ := hC w hw info hinfo
  refine ⟨T, ?_, ?_⟩
  · refine core_arith C T _ _ _ hT hz ?_
    rcases hcase with ⟨-, -, h3, -⟩ | ⟨-, -, -, h4, -⟩
    · exact .inl h3
    · exact .inr h4
  · rcases hcase with ⟨h1, h2, -, h4⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact .inl ⟨h1, h2, fun t i => (h4 t i).trans hB⟩
    · exact .inr ⟨h1, h2, h3, core_arith2 C _ _ _ hz h4, fun t ht i => (h5 t ht i).trans hB⟩

end MobilityMatters.Survey.BfsAgents.DispersedAbs
