module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases

@[expose] public section

/-!
# Tree depth parity is the bipartition (hub task #2393 split)

| source | Lean name | status |
|---|---|---|
| bipartite graph, SideTree | `sideTree_side_ne` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflySides

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases

/-- Two different colours out of two: one is a given colour exactly when the other is not. -/
theorem fin2_eq_iff_not_of_ne {a b x : Fin 2} (h : a ≠ b) : (a = x ↔ ¬ b = x) := by
  revert a b x; decide

/-- Two different colours out of two cannot agree on being a given colour. -/
theorem fin2_not_iff_of_ne {a b x : Fin 2} (h : a ≠ b) : ¬ (a = x ↔ b = x) := by
  revert a b x; decide

/-- Along a `SideTree`, the colour of a home under a 2-colouring equals the root's colour
exactly at even depth. -/
theorem sideTree_colour_parity (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (par : Fin k → Option (Fin w.D)) (c : w.H.Coloring (Fin 2)) (depth : Fin k → ℕ)
    (hd : ∀ i, (par i = none ↔ depth i = 0) ∧
      ∀ q, par i = some q → q.val < w.G.degree (home i) ∧
        ∃ j, home j = w.G.nbr (home i) q ∧ depth i = depth j + 1)
    (i₀ : Fin k) (hroot : ∀ i, par i = none → i = i₀) :
    ∀ d i, depth i = d → (c (home i) = c (home i₀) ↔ depth i % 2 = 0) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro i hi
    rcases Nat.eq_zero_or_pos d with h0 | hpos
    · have hn : par i = none := (hd i).1.2 (hi.trans h0)
      have := hroot i hn
      subst this
      simp [hi, h0]
    · obtain ⟨q, hq⟩ : ∃ q, par i = some q := by
        cases h : par i with
        | none => exact absurd ((hd i).1.1 h) (by omega)
        | some q => exact ⟨q, rfl⟩
      obtain ⟨hlt, j, hj, hdj⟩ := (hd i).2 q hq
      have hadj : w.H.Adj (home i) (home j) := (w.compat _ _).2 ⟨q, hlt, hj.symm⟩
      have hne : c (home i) ≠ c (home j) := c.valid hadj
      have ihj := ih (depth j) (by omega) j rfl
      rw [fin2_eq_iff_not_of_ne hne, ihj, hdj]
      omega

/-- On a bipartite graph the side bits of a spanning tree on dispersed homes form a proper
2-colouring: adjacent homes have different sides. -/
theorem sideTree_side_ne (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (par : Fin k → Option (Fin w.D)) (side : Fin k → Bool)
    (hb : letI := w.hAdj; MobilityMatters.Graphs.IsBipartiteTopology w.H)
    (hhome : Function.Bijective home) (ht : SideTree w home par side) (i j : Fin k)
    (hadj : w.H.Adj (home i) (home j)) : side i ≠ side j := by
  obtain ⟨c⟩ : w.H.Colorable 2 := hb
  obtain ⟨⟨depth, hdepth⟩, i₀, _, hroot⟩ := ht
  have key := sideTree_colour_parity w home par c depth (fun i => (hdepth i).2) i₀ hroot
  have hi := key _ i rfl
  have hj := key _ j rfl
  have hne : c (home i) ≠ c (home j) := c.valid hadj
  rw [(hdepth i).1, (hdepth j).1]
  intro heq
  have hpar : depth i % 2 = depth j % 2 := by
    by_contra hp
    simp only [decide_eq_decide] at heq
    omega
  exact fin2_not_iff_of_ne hne (hi.trans (hpar ▸ hj.symm))

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflySides
