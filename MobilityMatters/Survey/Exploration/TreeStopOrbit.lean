module

public import MobilityMatters.Survey.Exploration.ChooseNextTree
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section

/-! A finite-period coverage lemma for the right-hand traversal of a tree.

This is a combinatorial ingredient only: the period is an external hypothesis,
not information available to an agent in the generated unknown-size models. -/

namespace MobilityMatters.Survey.Exploration.TreeStopOrbit

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.ChooseNextTree

variable {V : Type*} {D : ℕ} [Finite V]
variable (G : PortGraph V D) (H : SimpleGraph V)
variable (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)

include compat in
/-- Each directed edge occurs in the orbit, not merely each node. -/
theorem orbit_visits_dart (htree : H.IsTree) (d₀ d : Dart G) :
    ∃ k, orb G d₀ k = d := by
  obtain ⟨j, hj⟩ := orbit_visits G H compat htree d₀ d.1.1
  have hu : UsedN G d₀ d.1.1 (orb G d₀ j).1.2.val := ⟨j, hj, rfl⟩
  obtain ⟨k, hk, hp⟩ := usedN_all G H compat htree.isAcyclic d₀ d.1.1 _ hu d.1.2.val d.2
  refine ⟨k, Subtype.ext (Prod.ext hk ?_)⟩
  exact Fin.ext hp

include compat in
/-- Any positive period contains every directed edge. -/
theorem period_covers_darts (htree : H.IsTree) (d₀ : Dart G) (N : ℕ)
    (hN : 0 < N) (hperiod : (next G)^[N] d₀ = d₀) (d : Dart G) :
    ∃ k < N, orb G d₀ k = d := by
  obtain ⟨j, hj⟩ := orbit_visits_dart G H compat htree d₀ d
  refine ⟨j % N, Nat.mod_lt _ hN, ?_⟩
  have h : Function.IsPeriodicPt (next G) N d₀ := hperiod
  exact (h.iterate_mod_apply j).trans hj

include compat in
/-- In particular the first period visits every node and ends at its initial dart. -/
theorem period_covers_nodes (htree : H.IsTree) (d₀ : Dart G) (N : ℕ)
    (hN : 0 < N) (hperiod : (next G)^[N] d₀ = d₀) (v : V) :
    ∃ k < N, (orb G d₀ k).1.1 = v := by
  obtain ⟨j, hj⟩ := orbit_visits G H compat htree d₀ v
  refine ⟨j % N, Nat.mod_lt _ hN, ?_⟩
  have h : Function.IsPeriodicPt (next G) N d₀ := hperiod
  exact (congrArg (fun d : Dart G => d.1.1) (h.iterate_mod_apply j)).trans hj

/-- A complete traversal exists within the number of valid directed edges. This is
an activation bound on the combinatorial walk, not a bound on asynchronous rounds. -/
theorem exists_bounded_period (d₀ : Dart G) :
    ∃ N, 0 < N ∧ N ≤ Nat.card (Dart G) ∧ (next G)^[N] d₀ = d₀ := by
  classical
  letI := Fintype.ofFinite (Dart G)
  obtain ⟨n, hn, hp⟩ := exists_period G d₀
  have hmem : d₀ ∈ Function.periodicPts (next G) := ⟨n, hn, hp⟩
  refine ⟨Function.minimalPeriod (next G) d₀, ?_, ?_, ?_⟩
  · exact Function.minimalPeriod_pos_of_mem_periodicPts hmem
  · simpa only [Nat.card_eq_fintype_card] using
      (Function.minimalPeriod_le_card (f := next G) (x := d₀))
  · exact Function.isPeriodicPt_minimalPeriod (next G) d₀

end MobilityMatters.Survey.Exploration.TreeStopOrbit
