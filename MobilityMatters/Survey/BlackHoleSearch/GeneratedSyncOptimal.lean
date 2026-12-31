module

public import MobilityMatters.Survey.BlackHoleSearch.GeneratedResults

@[expose] public section

/-! Instancewise optimal synchronous map protocols. No computation cost is measured. -/
namespace MobilityMatters.Survey.BlackHoleSearch.GeneratedSyncOptimal
open MobilityMatters.Formalization MobilityMatters.Assemble.BlackHole
open MobilityMatters.Survey.BlackHoleSearch.Models MobilityMatters.Survey.BlackHoleSearch.Generated

private theorem finite_cost (a : Algo axes_sync_map) (w : GraphInst)
    (hs : SolvesAt axes_sync_map a w) : ∃ m, CostBound axes_sync_map a w m := by
  classical
  change ∀ b : Fin w.n, b ≠ w.h → _ at hs
  have ht : ∀ b : Fin w.n, ∃ t : ℕ, b ≠ w.h →
      Papers.BlackHoleSyncModel.SSolved (Papers.BlackHoleModel.net w.G) b
        (Papers.BlackHoleSyncModel.srun (k := team axes_sync_map a)
          (Papers.BlackHoleModel.net w.G) b w.h (proto axes_sync_map a w) t) := by
    intro b
    by_cases hb : b = w.h
    · exact ⟨0, fun h => (h hb).elim⟩
    · obtain ⟨_, t, ht⟩ := hs b hb
      exact ⟨t, fun _ => ht⟩
  choose t ht using ht
  refine ⟨Finset.univ.sup t, ?_⟩
  change ∀ b : Fin w.n, b ≠ w.h → ∃ T, T ≤ _ ∧ _
  intro b hb
  exact ⟨t b, Finset.le_sup (Finset.mem_univ b), ht b hb⟩

def feasible (w : GraphInst) (m : ℕ) : Prop :=
  ∃ a : Algo axes_sync_map, team axes_sync_map a = 2 ∧ CostBound axes_sync_map a w m

noncomputable instance (w : GraphInst) : DecidablePred (feasible w) := Classical.decPred _

theorem exists_feasible (w : GraphInst) : ∃ m, feasible w m := by
  obtain ⟨m, hm⟩ := finite_cost _ w (syncMapAlgo_solves w)
  exact ⟨m, syncMapAlgo, rfl, hm⟩

noncomputable def best (w : GraphInst) : Algo axes_sync_map :=
  Classical.choose (Nat.find_spec (exists_feasible w))

private theorem best_spec (w : GraphInst) :
    team axes_sync_map (best w) = 2 ∧
    CostBound axes_sync_map (best w) w (Nat.find (exists_feasible w)) :=
  Classical.choose_spec (Nat.find_spec (exists_feasible w))

noncomputable def optimalAlgo : MapAlgo .arbitrary .sync where
  P w := (best w).P w
  k := 2

theorem optimal_spec (w : GraphInst) :
    SolvesAt axes_sync_map optimalAlgo w ∧
    CostBound axes_sync_map optimalAlgo w (Nat.find (exists_feasible w)) := by
  have h := (best_spec w).2
  have hk := (best_spec w).1
  have hcost : CostBound axes_sync_map optimalAlgo w (Nat.find (exists_feasible w)) := by
    change (best w).k = 2 at hk
    simpa only [CostBound, CostBoundWith, axes_sync_map, graph, home, proto, protoOf, team, teamOf, tokensOf, marked, optimalAlgo, hk] using h
  constructor
  · change ∀ b : Fin w.n, b ≠ w.h → _
    intro b hb
    obtain ⟨t, _, ht⟩ := hcost b hb
    exact ⟨by decide, t, ht⟩
  · exact hcost

theorem optimal_cost (w : GraphInst) (a : Algo axes_sync_map)
    (ha : team axes_sync_map a ≤ 2) (hs : SolvesAt axes_sync_map a w)
    (hc : ∃ m, CostBound axes_sync_map a w m) :
    cost axes_sync_map optimalAlgo w ≤ cost axes_sync_map a w := by
  classical
  have hk : team axes_sync_map a = 2 := by
    have := sync_map_needs_two a w hs
    omega
  have hadm : Admitted axes_sync_map w := fun h => nomatch h
  have hfind : CostBound axes_sync_map a w (cost axes_sync_map a w) := by
    unfold cost
    simp only [hadm, ↓reduceDIte, ↓reduceIte, hc]
    exact Nat.find_spec hc
  have hmin : Nat.find (exists_feasible w) ≤ cost axes_sync_map a w :=
    Nat.find_min' _ ⟨a, hk, hfind⟩
  exact (cost_le _ _ _ _ (optimal_spec w).2).trans hmin

-- The two degenerate proofs of the approximation rows (`result_sync_map_93`, `result_sync_map_27_8`)
-- were removed by hub task 173 (18 Nov 2026): the rows are NOT STATED, because the generated
-- statement dropped polynomial time and a classically selected optimum met it trivially.

end MobilityMatters.Survey.BlackHoleSearch.GeneratedSyncOptimal
