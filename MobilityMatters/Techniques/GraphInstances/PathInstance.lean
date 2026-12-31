module

public import MobilityMatters.Assemble.GraphAgents.Core
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

/-!
# The path as a port graph and as a graph-agent instance

A path of `m + 2` nodes: the port `0` of a node leads to the next node (to the previous one at the
last node), the port `1` of an inner node to the previous one (`pathPG`); its footprint is
Mathlib's `pathGraph` (`path_adj_iff`), a tree (`pathGraph_card_edge`, `pathGraph_isTree`); the
instance `pathInst` puts `k` agents on node `0`.

Moved verbatim (same namespace, same names) on 18 Dec 2026 from
`Survey/Dispersion/PathInstance.lean` (hub task 4674, technique layer): dispersion, exploration,
rendezvous and collaborative exploration use it.  The family file keeps `pathInst_ok`, which reads
the parts of a model.
-/

namespace MobilityMatters.Survey.Dispersion.PathInstance

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Graphs.AgentsRound

/-- The neighbour through a port. -/
def pnbr (m : ℕ) (v : Fin (m + 2)) (q : Fin 2) : Fin (m + 2) :=
  if h : q.val = 0 ∧ v.val < m + 1 then ⟨v.val + 1, by omega⟩
  else ⟨v.val - 1, by have := v.isLt; omega⟩

/-- The number of ports: one at the ends, two inside. -/
def pdeg (m : ℕ) (v : Fin (m + 2)) : ℕ := if v.val = 0 ∨ v.val = m + 1 then 1 else 2

/-- The port of the neighbour that leads back. -/
def prev (m : ℕ) (v : Fin (m + 2)) (q : Fin 2) : Fin 2 :=
  if q.val = 0 ∧ v.val < m + 1 ∧ v.val + 1 < m + 1 then 1 else 0

/-- **The path port graph.** -/
def pathPG (m : ℕ) : PortGraph (Fin (m + 2)) 2 where
  degree := pdeg m
  degree_le := by intro v; unfold pdeg; split_ifs <;> omega
  nbr := pnbr m
  nbr_inj := by
    rintro ⟨v, hv⟩ ⟨p, hp2⟩ ⟨q, hq2⟩ hp hq hpq heq
    apply hpq
    simp only [pdeg, pnbr] at hp hq heq
    split_ifs at hp hq heq <;> simp only [Fin.val_mk, Fin.val_zero, Fin.val_one, Fin.isValue, Fin.mk.injEq, Fin.ext_iff] at * <;> omega
  rev := prev m
  rev_valid := by
    rintro ⟨v, hv⟩ ⟨q, hq2⟩ hq
    simp only [pdeg, pnbr, prev] at hq ⊢
    interval_cases q <;> split_ifs at hq ⊢ <;> simp_all [pdeg] <;> (try split_ifs) <;> omega
  rev_spec := by
    rintro ⟨v, hv⟩ ⟨q, hq2⟩ hq
    have hq' : q < pdeg m ⟨v, hv⟩ := hq
    unfold pdeg at hq'
    apply Fin.ext
    interval_cases q
    · by_cases h1 : v < m + 1
      · by_cases h2 : v + 1 < m + 1
        · simp [pnbr, prev, h1, h2]
        · simp [pnbr, prev, h1, h2]
      · simp [pnbr, prev, h1]
        split_ifs <;> simp <;> omega
    · split_ifs at hq' with h
      · omega
      · have h' : ¬ (v = 0 ∨ v = m + 1) := h
        simp [pnbr, prev]
        split_ifs <;> simp <;> omega

theorem path_adj_iff (m : ℕ) (v w : Fin (m + 2)) :
    (SimpleGraph.pathGraph (m + 2)).Adj v w ↔
      ∃ p : Fin 2, p.val < pdeg m v ∧ pnbr m v p = w := by
  obtain ⟨v, hv⟩ := v
  obtain ⟨w, hw⟩ := w
  rw [SimpleGraph.pathGraph_adj]
  simp only [Fin.val_mk]
  constructor
  · rintro (h | h)
    · refine ⟨0, ?_, ?_⟩
      · show 0 < pdeg m ⟨v, hv⟩
        unfold pdeg; split_ifs <;> omega
      · have : v < m + 1 := by omega
        simp [pnbr, this, Fin.ext_iff]
        omega
    · by_cases hvm : v = m + 1
      · refine ⟨0, ?_, ?_⟩
        · show 0 < pdeg m ⟨v, hv⟩
          unfold pdeg; split_ifs <;> omega
        · have : ¬ v < m + 1 := by omega
          simp [pnbr, this, Fin.ext_iff]
          omega
      · refine ⟨1, ?_, ?_⟩
        · show 1 < pdeg m ⟨v, hv⟩
          unfold pdeg
          have : ¬ (v = 0 ∨ v = m + 1) := by omega
          simp only [Fin.val_mk, this, if_false]
          norm_num
        · simp [pnbr, Fin.ext_iff]
          omega
  · rintro ⟨⟨p, hp2⟩, hp, heq⟩
    simp only [pdeg, pnbr] at hp heq
    interval_cases p <;> split_ifs at hp heq <;> simp_all [Fin.ext_iff] <;> omega

/-- The edges of the path: one per node but the last. -/
theorem pathGraph_card_edge (n : ℕ) :
    Nat.card (SimpleGraph.pathGraph (n + 1)).edgeSet = n := by
  let f : Fin n → (SimpleGraph.pathGraph (n + 1)).edgeSet := fun i =>
    ⟨s(⟨i.val, by omega⟩, ⟨i.val + 1, by omega⟩), by
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj]; left; rfl⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j hij
      have := congrArg Subtype.val hij
      simp only [f, Sym2.eq_iff, Fin.mk.injEq] at this
      apply Fin.ext
      omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h u v =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
        rcases he with h | h
        · refine ⟨⟨u.val, by omega⟩, ?_⟩
          apply Subtype.ext
          simp only [f]
          congr 1 <;> apply Fin.ext <;> simp <;> omega
        · refine ⟨⟨v.val, by omega⟩, ?_⟩
          apply Subtype.ext
          simp only [f]
          rw [Sym2.eq_swap]
          congr 1 <;> apply Fin.ext <;> simp <;> omega
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The path is a tree.** -/
theorem pathGraph_isTree (n : ℕ) : (SimpleGraph.pathGraph (n + 1)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.pathGraph_connected n, ?_⟩
  rw [pathGraph_card_edge, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **The path instance**: `k` agents on node `0` of the path of `m + 2` nodes. -/
noncomputable def pathInst (m k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance where
  n := m + 2
  D := 2
  G := pathPG m
  H := SimpleGraph.pathGraph (m + 2)
  hAdj := Classical.decRel _
  compat := path_adj_iff m
  team := k
  hteam := hk
  start := fun _ => 0
  labels := fun i => i.val
  blackHole := 0
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

end MobilityMatters.Survey.Dispersion.PathInstance
