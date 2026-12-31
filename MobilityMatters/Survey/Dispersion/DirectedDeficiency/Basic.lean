module

public import MobilityMatters.Assemble.GraphAgents.DirectedCore
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Multiset.Count
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The deficiency of a directed graph (hub task #7365)

[Italiano2022Directed] p. 4 (after Kutten): the deficiency is the number of edges needed to add to the graph
to make it Eulerian ("each vertex has the equal number of incoming and outgoing edges"), formally the sum
over the nodes of `δ_in - δ_out` where `δ_in > δ_out`.  The engine's `DiGraph` has no in-ports; the
in-degree below is a quantity of the instance that no robot reads.

| statement | Lean name | status |
|---|---|---|
| the in-degree, the deficiency as the sum of p. 4 | `indeg`, `deficiency` | DEFINED |
| in-degrees and out-degrees have the same sum | `sum_indeg` | PROVED |
| every set of added arcs that makes in- and out-degrees equal has at least `deficiency` arcs | `deficiency_le` | PROVED |
| some set of `deficiency` added arcs does so | `deficiency_attained` | PROVED |
| the deficiency is `0` iff in- and out-degrees are equal | `deficiency_eq_zero_iff` | PROVED |

The value on the directed cycle is in `DirectedDeficiency.lean` (`deficiency_cycle`).
-/

namespace MobilityMatters.Survey.Dispersion.DirectedDeficiency

open MobilityMatters.Assemble.DirectedAgents

variable {n : ℕ}

/-- The in-degree of a node: the number of arcs that end there. -/
def indeg (G : DiGraph n) (v : Fin n) : ℕ :=
  ∑ u, ∑ p : Fin (G.deg u), if G.head u p = v then 1 else 0

/-- **The deficiency** ([Italiano2022Directed] p. 4): the sum of `in - out` over the nodes with `in > out`. -/
def deficiency (G : DiGraph n) : ℕ := ∑ v, (indeg G v - G.deg v)

theorem sum_indeg (G : DiGraph n) : ∑ v, indeg G v = ∑ v, G.deg v := by
  unfold indeg
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  simp

theorem deficiency_eq_zero_iff (G : DiGraph n) : deficiency G = 0 ↔ ∀ v, indeg G v = G.deg v := by
  unfold deficiency
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    have h1 : ∀ v ∈ Finset.univ, indeg G v ≤ G.deg v := fun v hv => by have := h v hv; omega
    have h2 := (Finset.sum_eq_sum_iff_of_le h1).1 (sum_indeg G)
    exact fun v => h2 v (Finset.mem_univ v)
  · intro h v _
    rw [h v]; omega

/-- After adding the arcs of `A` (pairs tail, head), every node has as many in-arcs as out-arcs. -/
def Balances (G : DiGraph n) (A : List (Fin n × Fin n)) : Prop :=
  ∀ v, indeg G v + (A.map Prod.snd).count v = G.deg v + (A.map Prod.fst).count v

theorem sum_count (l : List (Fin n)) : ∑ v, l.count v = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons, Finset.sum_add_distrib, ih, List.length_cons]
    simp

/-- **At least `deficiency` arcs must be added.** -/
theorem deficiency_le {G : DiGraph n} {A : List (Fin n × Fin n)} (h : Balances G A) :
    deficiency G ≤ A.length := by
  have h1 : deficiency G ≤ ∑ v, (A.map Prod.fst).count v :=
    Finset.sum_le_sum fun v _ => by have := h v; omega
  rwa [sum_count, List.length_map] at h1

/-- A list with given multiplicities. -/
theorem exists_count (f : Fin n → ℕ) : ∃ l : List (Fin n), ∀ v, l.count v = f v := by
  refine ⟨(∑ v, Multiset.replicate (f v) v).toList, fun v => ?_⟩
  rw [← Multiset.coe_count, Multiset.coe_toList, Multiset.count_sum']
  simp [Multiset.count_replicate]

/-- **`deficiency` added arcs are enough.** -/
theorem deficiency_attained (G : DiGraph n) :
    ∃ A : List (Fin n × Fin n), Balances G A ∧ A.length = deficiency G := by
  obtain ⟨l, hl⟩ := exists_count fun v => indeg G v - G.deg v
  obtain ⟨l', hl'⟩ := exists_count fun v => G.deg v - indeg G v
  have h1 : l.length = deficiency G := by
    rw [← sum_count]; exact Finset.sum_congr rfl fun v _ => hl v
  have h2 : l'.length = ∑ v, (G.deg v - indeg G v) := by
    rw [← sum_count]; exact Finset.sum_congr rfl fun v _ => hl' v
  have h3 : l.length = l'.length := by
    have e : ∑ v, ((indeg G v - G.deg v) + G.deg v) = ∑ v, ((G.deg v - indeg G v) + indeg G v) :=
      Finset.sum_congr rfl fun v _ => by omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_indeg] at e
    rw [h1, h2]
    unfold deficiency
    omega
  refine ⟨l.zip l', fun v => ?_, ?_⟩
  · rw [List.map_fst_zip (by omega), List.map_snd_zip (by omega), hl, hl']
    omega
  · rw [List.length_zip, ← h3, Nat.min_self, h1]

end MobilityMatters.Survey.Dispersion.DirectedDeficiency

#print axioms MobilityMatters.Survey.Dispersion.DirectedDeficiency.deficiency_le
#print axioms MobilityMatters.Survey.Dispersion.DirectedDeficiency.deficiency_attained
