module

public import MobilityMatters.Assemble.BroadcastAgents
public import MobilityMatters.Formalization.Framework.GraphQuantities

@[expose] public section

/-!
# The graph quantities of a `broadcast-agents` instance (task #49, step 2a, 16 Nov 2026)

New, hand-written part of the family's engine (APPROVAL #49, option 1): the genuine values of
`GraphQuantities` on a `BInstance`, for the model `assembleT ax goal`.  Additive:
`Assemble/BroadcastAgents.lean`, `assemble`, `assembleT` and every model of
`Survey/BroadcastAgents/Models` are unchanged.

The **source agent** is the agent `0` (only it is informed at the start, `initState`); the
**ignorant agents** are the others.  Starts are those of the instance (`BInstance.start`).

| quantity | definition here | source | status |
|---|---|---|---|
| `minDegree` | `SimpleGraph.minDegree` of `G` | [Moses2025Broadcast] Thm 11, p. 23 (`δ`) | DEFINED |
| `vertexConnected k` | `k < n` and `G` minus any `< k` nodes is connected (`instVertexConnected`) | [Moses2025Broadcast] Thm 11, p. 23 | DEFINED |
| `sourceBond` | the largest cut `δ(A)` with `G[A]`, `G[V ∖ A]` connected, every ignorant start in `A`, the source's start outside, no node with two cut edges (`instSourceBond`) | [Moses2025Broadcast] Thm 12, Cor 13, p. 24 | DEFINED |
| `sourceDistance` | `max` over the ignorant agents `i` of `dist_G(start 0, start i)` (`instSourceDistance`) | [Moses2026Broadcasting] Lemma 22, p. 9 (`r`) | DEFINED |
| `twoRowGrid` | `IsTwoRowGrid G`: a `2 × b` grid, `b ≥ 1`, with the adjacency of `IsGrid` | [Das2026Broadcast] Thms 5.1-5.2, pp. 11-12 (printed; PDF pp. 12-13) | DEFINED |

`sourceBond` is a maximum over a finite set (`Finset.sup` over the node sets), so it is the
genuine value; it is `0` exactly when no such matching bond exists (then a bound `team < 0`
says nothing on that instance, which is not vacuity of the statement in general).
-/

namespace MobilityMatters.Assemble.BroadcastAgents

open MobilityMatters.Formalization

/-- A **`2 × b` grid**, `b ≥ 1`, with the adjacency of `IsGrid` (APPROVAL #49, D2). -/
def IsTwoRowGrid {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ b : ℕ, 1 ≤ b ∧ ∃ f : Fin n ≃ Fin 2 × Fin b, ∀ u v, G.Adj u v ↔
    (((f u).1 = (f v).1 ∧ ((f u).2.val + 1 = (f v).2.val ∨ (f v).2.val + 1 = (f u).2.val)) ∨
     ((f u).2 = (f v).2 ∧ ((f u).1.val + 1 = (f v).1.val ∨ (f v).1.val + 1 = (f u).1.val)))

/-- A `2 × b` grid is a grid. -/
theorem IsTwoRowGrid.isGrid {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsTwoRowGrid G) :
    IsGrid G := by
  obtain ⟨b, hb, f, hf⟩ := h
  exact ⟨2, b, by omega, hb, f, hf⟩

/-- A `2 × b` grid has `2 b` nodes. -/
theorem IsTwoRowGrid.size {n : ℕ} {G : SimpleGraph (Fin n)} (h : IsTwoRowGrid G) :
    ∃ b : ℕ, 1 ≤ b ∧ n = 2 * b := by
  obtain ⟨b, hb, f, _⟩ := h
  exact ⟨b, hb, by simpa using Fintype.card_congr f⟩

/-- The **minimum degree** of the underlying graph. -/
noncomputable def instMinDegree (w : BInstance) : ℕ := by
  classical
  exact w.G.minDegree

/-- The underlying graph is **`k`-vertex-connected**: it has more than `k` nodes, and deleting
fewer than `k` nodes leaves it connected. -/
def instVertexConnected (k : ℕ) (w : BInstance) : Prop :=
  k < w.n ∧ ∀ S : Finset (Fin w.n), S.card < k →
    (w.G.induce ((↑S : Set (Fin w.n))ᶜ)).Connected

/-- The **distance from the source to the ignorant agents**: the largest distance in the
underlying graph from the start of the source agent `0` to the start of an ignorant agent
(`0` for a team without agents). -/
noncomputable def instSourceDistance (w : BInstance) : ℕ :=
  if h : 0 < w.team then
    (Finset.univ.filter fun i : Fin w.team => i.val ≠ 0).sup
      fun i => w.G.dist (w.start ⟨0, h⟩) (w.start i)
  else 0

/-- The number of edges of the cut `δ(A)`: the adjacent pairs `(u, v)` with `u ∈ A`, `v ∉ A`
(each cut edge is counted once). -/
noncomputable def cutSize (w : BInstance) (A : Finset (Fin w.n)) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin w.n × Fin w.n =>
    p.1 ∈ A ∧ p.2 ∉ A ∧ w.G.Adj p.1 p.2).card

/-- **`δ(A)` is a matching bond separating the source from the ignorant agents**: `G[A]` and
`G[V ∖ A]` are connected (so `δ(A)` is a bond, a minimal cut, of the connected graph), every
ignorant agent starts in `A`, the source agent `0` starts outside `A`, and no node has two
neighbours across the cut (the cut edges are pairwise disjoint). -/
def IsSourceMatchingBond (w : BInstance) (A : Finset (Fin w.n)) : Prop :=
  (w.G.induce (↑A : Set (Fin w.n))).Connected ∧
  (w.G.induce ((↑A : Set (Fin w.n))ᶜ)).Connected ∧
  (∀ i : Fin w.team, i.val ≠ 0 → w.start i ∈ A) ∧
  (∀ i : Fin w.team, i.val = 0 → w.start i ∉ A) ∧
  ∀ u v v' : Fin w.n, w.G.Adj u v → w.G.Adj u v' →
    (u ∈ A ↔ v ∉ A) → (u ∈ A ↔ v' ∉ A) → v = v'

/-- The **source bond**: the largest number of edges of a matching bond separating the source
from the ignorant agents (`IsSourceMatchingBond`), `0` when there is none. -/
noncomputable def instSourceBond (w : BInstance) : ℕ := by
  classical
  exact Finset.univ.sup fun A : Finset (Fin w.n) =>
    if IsSourceMatchingBond w A then cutSize w A else 0

/-- A matching bond separating the source from the ignorant agents is at most the source
bond. -/
theorem cutSize_le_instSourceBond (w : BInstance) (A : Finset (Fin w.n))
    (hA : IsSourceMatchingBond w A) : cutSize w A ≤ instSourceBond w := by
  classical
  unfold instSourceBond
  have := Finset.le_sup (f := fun A : Finset (Fin w.n) =>
    if IsSourceMatchingBond w A then cutSize w A else 0) (Finset.mem_univ A)
  simpa [hA] using this

/-- **The genuine graph quantities** of the model `assembleT ax goal` (APPROVAL #49, D1). -/
noncomputable def broadcastQuantities (ax : BroadcastAxes) (goal : BroadcastGoal) :
    GraphQuantities (assembleT ax goal) where
  minDegree := fun w : BInstance => instMinDegree w
  sourceBond := fun w : BInstance => instSourceBond w
  sourceDistance := fun w : BInstance => instSourceDistance w
  vertexConnected := fun k (w : BInstance) => instVertexConnected k w
  twoRowGrid := fun w : BInstance => IsTwoRowGrid w.G

/-- The `minDegree` field of `broadcastQuantities ax goal` on an instance `w` is `instMinDegree w`, the minimum degree of `w.G` (definitional, `rfl`). -/
theorem broadcastQuantities_minDegree (ax : BroadcastAxes) (goal : BroadcastGoal)
    (w : BInstance) : (broadcastQuantities ax goal).minDegree w = instMinDegree w := rfl

/-- The `sourceBond` field of `broadcastQuantities ax goal` on an instance `w` is `instSourceBond w`, the largest matching-bond cut separating the source from the ignorant agents (definitional, `rfl`). -/
theorem broadcastQuantities_sourceBond (ax : BroadcastAxes) (goal : BroadcastGoal)
    (w : BInstance) : (broadcastQuantities ax goal).sourceBond w = instSourceBond w := rfl

/-- The `sourceDistance` field of `broadcastQuantities ax goal` on an instance `w` is `instSourceDistance w`, the largest graph distance from the source start to an ignorant agent start (definitional, `rfl`). -/
theorem broadcastQuantities_sourceDistance (ax : BroadcastAxes) (goal : BroadcastGoal)
    (w : BInstance) : (broadcastQuantities ax goal).sourceDistance w = instSourceDistance w := rfl

/-- For every `k`, `(broadcastQuantities ax goal).vertexConnected k w` holds iff `instVertexConnected k w`, that is `k < w.n` and deleting fewer than `k` nodes leaves `w.G` connected (definitional, `Iff.rfl`). -/
theorem broadcastQuantities_vertexConnected (ax : BroadcastAxes) (goal : BroadcastGoal)
    (k : ℕ) (w : BInstance) :
    (broadcastQuantities ax goal).vertexConnected k w ↔ instVertexConnected k w := Iff.rfl

/-- `(broadcastQuantities ax goal).twoRowGrid w` holds iff the underlying graph `w.G` is a `2 × b` grid, `IsTwoRowGrid w.G` (definitional, `Iff.rfl`). -/
theorem broadcastQuantities_twoRowGrid (ax : BroadcastAxes) (goal : BroadcastGoal)
    (w : BInstance) : (broadcastQuantities ax goal).twoRowGrid w ↔ IsTwoRowGrid w.G := Iff.rfl

end MobilityMatters.Assemble.BroadcastAgents
