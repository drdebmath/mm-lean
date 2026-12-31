module

public import MobilityMatters.Graphs.Dynamics
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian

@[expose] public section

/-!
# Dynamic graph round kernel (work in progress)

This file isolates a single-agent synchronous move against a changing snapshot.
It does not yet assemble a survey `Model`: in particular, a team semantics must
represent ports, mutual exclusion, local observations and explicit termination.
-/
namespace MobilityMatters.Assemble.DynamicGraph

open MobilityMatters.Graphs

variable {V : Type*} [DecidableEq V]

/-- A request names a destination, or waits. A non-edge request is refused. -/
inductive Request (V : Type*) where
  | wait
  | move (destination : V)

open Classical in
/-- A synchronous move uses the snapshot for this round. -/
noncomputable def move (G : SimpleGraph V) (v : V) : Request V → V
  | .wait => v
  | .move u => if G.Adj v u then u else v

/-- Every successful move follows the current snapshot. -/
theorem move_legal (G : SimpleGraph V) (v : V) (a : Request V) :
    move G v a = v ∨ G.Adj v (move G v a) := by
  classical
  cases a with
  | wait => exact Or.inl rfl
  | move u =>
    by_cases h : G.Adj v u
    · exact Or.inr (by simpa [move, h] using h)
    · exact Or.inl (by simp [move, h])

/-- Delete precisely the undirected edge with endpoints `x` and `y`. -/
def deleteEdge (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact h.2 (Or.inr ⟨h2, h1⟩)
    · exact h.2 (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun v h => G.ne_of_adj h.1 rfl⟩

/-- Deletion introduces no edges and leaves every other edge unchanged. -/
theorem deleteEdge_spec (G : SimpleGraph V) (x y u v : V) :
    (deleteEdge G x y).Adj u v ↔
      G.Adj u v ∧ ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := Iff.rfl

/-- Our deletion is Mathlib's deletion of the corresponding undirected edge. -/
theorem deleteEdge_eq_deleteEdges (G : SimpleGraph V) (x y : V) :
    deleteEdge G x y = G.deleteEdges {s(x, y)} := by
  ext u v
  simp only [deleteEdge, SimpleGraph.deleteEdges, SimpleGraph.sdiff_adj,
    SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff]
  have h : G.Adj u v → u ≠ v := fun h => h.ne
  aesop

/-- Every edge deletion in a cycle of length at least three preserves connectivity. -/
theorem cycle_deleteEdge_connected (n : ℕ) (x y : Fin (n + 3)) :
    (deleteEdge (SimpleGraph.cycleGraph (n + 3)) x y).Connected := by
  rw [deleteEdge_eq_deleteEdges]
  apply SimpleGraph.Preconnected.connected_deleteEdges_of_not_isBridge
    SimpleGraph.cycleGraph_preconnected
  intro h
  exact h.not_isHamiltonian (SimpleGraph.isHamiltonian_cycleGraph (by omega))

/-- The adversary removes the requested edge; waiting needs no removal. -/
def block (G : SimpleGraph V) (v : V) : Request V → SimpleGraph V
  | .wait => G
  | .move u => deleteEdge G v u

/-- Every snapshot selected by the blocking adversary on a ring is connected. -/
theorem cycle_block_connected (n : ℕ) (v : Fin (n + 3)) (a : Request (Fin (n + 3))) :
    (block (SimpleGraph.cycleGraph (n + 3)) v a).Connected := by
  cases a with
  | wait => exact SimpleGraph.cycleGraph_connected
  | move u => exact cycle_deleteEdge_connected n v u

/-- The complete sequence of blocked snapshots is 1-interval connected. -/
theorem cycle_block_oneIntervalConnected (n : ℕ) (pos : ℕ → Fin (n + 3))
    (requests : ℕ → Request (Fin (n + 3))) :
    OneIntervalConnected (fun t => block (SimpleGraph.cycleGraph (n + 3)) (pos t) (requests t)) :=
  fun t => cycle_block_connected n (pos t) (requests t)

/-- One round of the blocking adversary leaves the agent at its current node. -/
theorem block_move (G : SimpleGraph V) (v : V) (a : Request V) :
    move (block G v a) v a = v := by
  classical
  cases a with
  | wait => rfl
  | move u => simp [move, block, deleteEdge]

/-- Given any sequence of requests, the agent blocked at its start never leaves. -/
theorem blocked_run (G : SimpleGraph V) (start : V) (requests : ℕ → Request V)
    (pos : ℕ → V) (h0 : pos 0 = start)
    (step : ∀ t, pos (t + 1) = move (block G (pos t) (requests t)) (pos t) (requests t)) :
    ∀ t, pos t = start := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih => rw [step, block_move, ih]

/-- A blocked agent misses every node distinct from its start. -/
theorem blocked_run_misses (G : SimpleGraph V) (start target : V)
    (hne : target ≠ start) (requests : ℕ → Request V) (pos : ℕ → V)
    (h0 : pos 0 = start)
    (step : ∀ t, pos (t + 1) = move (block G (pos t) (requests t)) (pos t) (requests t)) :
    ¬ ∃ t, pos t = target := by
  rintro ⟨t, ht⟩
  exact hne (ht.symm.trans (blocked_run G start requests pos h0 step t))

/-- A blocking execution simultaneously has connected snapshots and misses a target. -/
theorem cycle_blocked_run_misses (n : ℕ) (start target : Fin (n + 3))
    (hne : target ≠ start) (requests : ℕ → Request (Fin (n + 3)))
    (pos : ℕ → Fin (n + 3)) (h0 : pos 0 = start)
    (step : ∀ t, pos (t + 1) =
      move (block (SimpleGraph.cycleGraph (n + 3)) (pos t) (requests t)) (pos t)
        (requests t)) :
    OneIntervalConnected (fun t =>
      block (SimpleGraph.cycleGraph (n + 3)) (pos t) (requests t)) ∧
      ¬ ∃ t, pos t = target :=
  ⟨cycle_block_oneIntervalConnected n pos requests,
    blocked_run_misses _ start target hne requests pos h0 step⟩

#print axioms cycle_blocked_run_misses
#print axioms cycle_block_oneIntervalConnected
#print axioms move_legal
#print axioms deleteEdge_spec
#print axioms block_move
#print axioms blocked_run_misses

end MobilityMatters.Assemble.DynamicGraph
