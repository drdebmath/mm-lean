module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Shared radius bound of the switched `NbrIds` topologies (collaborative exploration)

One copy of the walk-length argument used by `LargeGlobal/NbrIdsCounterexample.lean` and
`LargeLocal/NbrIdsCounterexample.lean` (deduplication task 5084).  It replaces the proofs of
`LargeGlobalNbrIds.topology_walk_le` and `LargeLocalNbrIds.topology_walk_le` (with their private
helpers `exists_other` and `walk_from_left`); both old names remain as thin applications.

The lemma is abstract over the file-local graph construction: a graph `G` on a vertex type `V`,
a labelling `node c s x` of the vertices (copy `c`, side `s`, index `x`) that reaches every vertex,
the edges of `K_{m,m}` inside each copy except the switched edge `q`, and the switched edge from
copy `0` to copy `1`.  Each caller proves these facts for its own `topology m (some q)`.

No survey claim.

| Source | Lean name | Status |
|---|---|---|
| [Dereniowski2015Fast] Thm 3.4 counterexample (GA-nbr-ids), every node within 8 steps of the root | `switched_bipartite_walk_le_eight` | PROVED |
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Shared

private theorem fin_two_cases (s : Fin 2) : s = 0 ∨ s = 1 := by
  fin_cases s <;> simp

private theorem exists_ne_of_two_le {m : ℕ} (hm : 2 ≤ m) (x : Fin m) : ∃ y : Fin m, y ≠ x := by
  let z : Fin m := ⟨0, by omega⟩
  by_cases hx : x = z
  · refine ⟨⟨1, by omega⟩, ?_⟩
    rw [hx]
    intro he
    have hv := congrArg Fin.val he
    simp [z] at hv
  · exact ⟨z, Ne.symm hx⟩

/-- A left vertex other than the switched edge's endpoint reaches its entire copy in two steps. -/
private theorem walk_from_left {V : Type*} {m : ℕ} (G : SimpleGraph V)
    (node : Fin 2 → Fin 2 → Fin m → V) (q : Fin m × Fin m)
    (hkept : ∀ (c : Fin 2) (x y : Fin m), (x ≠ q.1 ∨ y ≠ q.1 + q.2) →
      G.Adj (node c 0 x) (node c 1 y))
    (a b : Fin m) (ha : a ≠ q.1) (hb : b ≠ q.1 + q.2) (c s : Fin 2) (x : Fin m) :
    ∃ p : G.Walk (node c 0 a) (node c s x), p.length ≤ 2 := by
  rcases fin_two_cases s with rfl | rfl
  · exact ⟨.cons (hkept c a b (.inl ha))
      (.cons (hkept c x b (.inr hb)).symm .nil), by simp⟩
  · exact ⟨.cons (hkept c a x (.inl ha)) .nil, by simp⟩

/-- In two copies of `K_{m,m}` (`2 ≤ m`) with the edge `q` of both copies switched across the
copies, every vertex is reached from `node 0 0 0` by a walk of length at most `8`. -/
theorem switched_bipartite_walk_le_eight {V : Type*} {m : ℕ} (G : SimpleGraph V)
    (node : Fin 2 → Fin 2 → Fin m → V) (hm : 2 ≤ m) (q : Fin m × Fin m)
    (hsurj : ∀ v : V, ∃ c s x, node c s x = v)
    (hkept : ∀ (c : Fin 2) (x y : Fin m), (x ≠ q.1 ∨ y ≠ q.1 + q.2) →
      G.Adj (node c 0 x) (node c 1 y))
    (hcross : G.Adj (node 0 0 q.1) (node 1 1 (q.1 + q.2)))
    (v : V) :
    ∃ p : G.Walk (node 0 0 ⟨0, by omega⟩) v, p.length ≤ 8 := by
  obtain ⟨a, ha⟩ := exists_ne_of_two_le hm q.1
  obtain ⟨b, hb⟩ := exists_ne_of_two_le hm (q.1 + q.2)
  obtain ⟨c, s, x, rfl⟩ := hsurj v
  obtain ⟨pr, hpr⟩ := walk_from_left G node q hkept a b ha hb 0 0 ⟨0, by omega⟩
  rcases fin_two_cases c with rfl | rfl
  · obtain ⟨pv, hpv⟩ := walk_from_left G node q hkept a b ha hb 0 s x
    refine ⟨pr.reverse.append pv, ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  · obtain ⟨pc, hpc⟩ := walk_from_left G node q hkept a b ha hb 0 0 q.1
    obtain ⟨pv, hpv⟩ := walk_from_left G node q hkept a b ha hb 1 s x
    have hnext := (hkept 1 a (q.1 + q.2) (.inl ha)).symm
    refine ⟨pr.reverse.append (pc.append (.cons hcross (.cons hnext pv))), ?_⟩
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
      SimpleGraph.Walk.length_cons]
    omega

end MobilityMatters.Survey.CollaborativeExploration.Shared
