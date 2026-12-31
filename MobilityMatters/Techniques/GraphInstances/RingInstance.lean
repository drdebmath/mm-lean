module

public import MobilityMatters.Assemble.GraphAgents.Core
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

@[expose] public section

/-!
# The ring as a port graph and as a graph-agent instance

The ring of `m + 3` nodes with port `0` towards the successor and port `1` towards the
predecessor (`ringPG`), and the instance `ringInst` with `k` agents on node `0`, labels
`0, …, k-1`, footprint `cycleGraph (m + 3)`.

Moved verbatim (same namespace, same names) on 18 Dec 2026 from
`Survey/Dispersion/RingTimeLowerLemmas.lean` (hub task 4674, technique layer): dispersion,
gathering-graphs, collaborative exploration and other families use it.  The family file keeps
`ringInst_ok`, `run_pos_near` and `card_le_of_dispersed`, which read the parts of a model or the
engine run facts of `Assemble.GraphAgentsFacts`.
-/

namespace MobilityMatters.Survey.Dispersion.RingTimeLower

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open Fin.CommRing

/-- The ring of `m + 3` nodes: port `0` leads to the successor, port `1` to the
predecessor. -/
def ringPG (m : ℕ) : PortGraph (Fin (m + 3)) 2 where
  degree := fun _ => 2
  degree_le := fun _ => le_rfl
  nbr := fun v q => if q.val = 0 then v + 1 else v - 1
  nbr_inj := by
    intro v p q _ _ hpq
    have h2 : (2 : Fin (m + 3)) ≠ 0 := by
      intro h
      have := congrArg Fin.val h
      simp at this
      rw [Nat.mod_eq_of_lt (by omega : 2 < m + 3)] at this
      exact absurd this (by decide)
    fin_cases p <;> fin_cases q
    · exact absurd rfl hpq
    · simp only [Fin.zero_eta, Fin.isValue, Fin.val_zero, ↓reduceIte, Fin.mk_one, Fin.val_one,
        one_ne_zero]
      intro h
      apply h2
      have : v + 1 - (v - 1) = 0 := by rw [h]; ring
      rw [← this]; ring
    · simp only [Fin.mk_one, Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte, Fin.zero_eta,
        Fin.val_zero]
      intro h
      apply h2
      have : v + 1 - (v - 1) = 0 := by rw [h]; ring
      rw [← this]; ring
    · exact absurd rfl hpq
  rev := fun _ q => if q.val = 0 then 1 else 0
  rev_valid := by intro v q _; split <;> decide
  rev_spec := by
    intro v q _
    fin_cases q <;> simp

/-- The ring instance: `k ≤ m + 3` agents, all on node `0`, with labels `0, …, k-1`. -/
def ringInst (m k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := m + 3
  D := 2
  G := ringPG m
  H := SimpleGraph.cycleGraph (m + 3)
  hAdj := inferInstance
  compat := by
    intro v w
    rw [SimpleGraph.cycleGraph_adj]
    constructor
    · rintro (h | h)
      · refine ⟨1, (by change ((1 : Fin 2) : ℕ) < 2; decide), ?_⟩
        change (if (1 : Fin 2).val = 0 then v + 1 else v - 1) = w
        simp only [Fin.isValue, Fin.val_one, one_ne_zero, ↓reduceIte]
        rw [← h]; ring
      · refine ⟨0, (by change ((0 : Fin 2) : ℕ) < 2; decide), ?_⟩
        change (if (0 : Fin 2).val = 0 then v + 1 else v - 1) = w
        simp only [Fin.isValue, Fin.val_zero, ↓reduceIte]
        rw [← h]; ring
    · rintro ⟨q, _, hq⟩
      change (if q.val = 0 then v + 1 else v - 1) = w at hq
      split at hq
      · right; rw [← hq]; ring
      · left; rw [← hq]; ring
  team := k
  hteam := hk
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

end MobilityMatters.Survey.Dispersion.RingTimeLower
