module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Collaborative exploration of trees, complete communication (`tree-global`)

Survey linkage (audit of hub task 333, 22 Nov 2026): class (c), results in its own models (the Section 3 game and a static offline model) that no other file uses. This file never states Theorem 2.1; the survey row `Claims.collaborative_exploration.obligation_lb_Disser2020General_tree_global_0` (Theorem 2.1) is PROVED over the generated model in `Survey/CollaborativeExploration/Rows/TreeGlobal.lean` through `Survey/CollaborativeExploration/TreeGlobal/TreeLower.lean` (hub task 465), not through this file. The catalogue record `collaborative-exploration/tree-global/lower_bound/Disser2020General` still lists no declaration (stale).

Survey variant `collaborative-exploration/tree-global`: `k` deterministic agents, global
communication, synchronous moves, a tree revealed online, all agents start at the root; the
measure is time, compared with the offline optimum `Theta(n/k + D)`.

Sources: Disser2020General (LB; Section 3 game, Lemma 4.1, Theorems 2.1-2.6, offline remark p. 2).
Other results listed for the variant (Fraigniaud2006Collective, Cosson2023BFDN, Cosson2024Mining,
Cosson2024Potential, Cosson2026Polylog) are upper bounds: STATED ONLY, not pursued.

The old file `Papers/Disser2020General.lean` is not edited (its model is not the paper's).

## Model (Disser2020General, Section 3)

* `GameState`: the revealed tree `T_t` (edge set on `Nat`), the visited set `A_t`, the positions
  `phi_t`.
* `ExplorerMove`: each agent stays or moves to a neighbour in `T_{t-1}`.
* `RevealerMove`: `T_t` is `T_{t-1}` with trees attached at unvisited vertices; `A_t = A_{t-1}` plus
  the new agent positions.
* The game ends when every vertex of the revealed tree is visited.

## Status table

| paper statement | Lean name | status |
|---|---|---|
| Section 3, tree exploration game | `GameState`, `ExplorerMove`, `RevealerMove` | DEFINED |
| p. 2, offline lower bound `Omega(n/k + D)`: depth part | `exploration_time_ge_depth` | PROVED (any connected graph, static) |
| p. 2, offline lower bound: `n/k` part | `exploration_time_mul_ge` | PROVED (any graph, static) |
| the same two for the revealed tree of a game (link from `IsRun` to `IsMoves`) | none | STATED ONLY (not linked) |
| Lemma 4.1 (hard tree, revealer strategy of Algorithm 1) | none | STATED ONLY (Claims 1-3 and the counting of `a_t(v)` are not formalised) |
| Theorem 2.1 / Corollary 2.2 (`Omega(log k / log log k)` for `k <= n log^c n`) | none here | NOT STATED here; Theorem 2.1 is PROVED over the generated model in `Survey/CollaborativeExploration/Rows/TreeGlobal.lean` (hub task 465) |
| Theorem 2.3, Corollary 2.4, Theorem 2.5, Theorem 2.6 | none | STATED ONLY (need Lemma 4.1) |
| upper bounds of the other listed papers | none | STATED ONLY |

The headline lower bound Theorem 2.1 is therefore NOT proved in this file (see the survey linkage above); only the elementary
offline lower bounds that make the competitive ratio meaningful are.
-/

namespace MobilityMatters.Variants.CollaborativeExploration.TreeGlobal

open SimpleGraph

/-- State of the tree exploration game (Disser2020General, Section 3) with `k` agents. -/
structure GameState (k : Nat) where
  /-- vertices of the revealed tree `T_t` -/
  verts : Finset Nat
  /-- edges of `T_t` -/
  edges : Set (Sym2 Nat)
  /-- visited vertices `A_t` -/
  visited : Finset Nat
  /-- positions `phi_t` -/
  pos : Fin k → Nat

/-- The revealed tree as a simple graph. -/
def GameState.graph {k : Nat} (s : GameState k) : SimpleGraph Nat := SimpleGraph.fromEdgeSet s.edges

/-- Explorer move: each agent stays or moves along an edge of the revealed tree. -/
def ExplorerMove {k : Nat} (s : GameState k) (φ : Fin k → Nat) : Prop :=
  ∀ i, φ i = s.pos i ∨ s.graph.Adj (s.pos i) (φ i)

/-- Revealer move: attach trees at unvisited vertices only (every new edge has no old visited
endpoint), then the new positions are visited. -/
def RevealerMove {k : Nat} (s : GameState k) (φ : Fin k → Nat) (t : GameState k) : Prop :=
  s.verts ⊆ t.verts ∧ s.edges ⊆ t.edges ∧
  (∀ e ∈ t.edges, e ∉ s.edges → ∀ v ∈ e, v ∈ s.verts → v ∉ s.visited) ∧
  t.visited = s.visited ∪ Finset.univ.image φ ∧ t.pos = φ

/-- Initial state: a tree `T_0` containing the root, all agents at the root. -/
def Initial {k : Nat} (root : Nat) (s : GameState k) : Prop :=
  s.visited = {root} ∧ (∀ i, s.pos i = root) ∧ root ∈ s.verts ∧ s.graph.IsTree

/-- A run of the game: the sequence of states. -/
def IsRun {k : Nat} (root : Nat) (S : Nat → GameState k) : Prop :=
  Initial root (S 0) ∧ ∀ t, ∃ φ, ExplorerMove (S t) φ ∧ RevealerMove (S t) φ (S (t + 1))

/-- The game ends at round `T` when every vertex is visited. -/
def Ended {k : Nat} (s : GameState k) : Prop := ↑s.verts ⊆ (↑s.visited : Set Nat)

section Static

variable {V : Type*} {G : SimpleGraph V}

/-- A static exploration: positions `φ t i`, all starting at `root`, moving along edges or staying. -/
def IsMoves {k : Nat} (G : SimpleGraph V) (root : V) (φ : Nat → Fin k → V) : Prop :=
  (∀ i, φ 0 i = root) ∧ ∀ t i, φ (t + 1) i = φ t i ∨ G.Adj (φ t i) (φ (t + 1) i)

/-- Vertices visited by round `T`. -/
def VisitedBy {k : Nat} (φ : Nat → Fin k → V) (T : Nat) : Set V :=
  {v | ∃ t ≤ T, ∃ i, φ t i = v}

lemma dist_le_round {k : Nat} {root : V} {φ : Nat → Fin k → V} (h : IsMoves G root φ)
    (hc : G.Connected) (t : Nat) (i : Fin k) : G.dist root (φ t i) ≤ t := by
  induction t with
  | zero => simp [h.1 i]
  | succ t ih =>
    rcases h.2 t i with e | a
    · rw [e]; omega
    · have := hc.dist_triangle (u := root) (v := φ t i) (w := φ (t+1) i)
      have h1 : G.dist (φ t i) (φ (t+1) i) ≤ 1 := by
        rw [SimpleGraph.dist_eq_one_iff_adj.mpr a]
      omega

/-- Depth part of the offline lower bound: a vertex at distance `D` from the root is visited
only after `D` rounds (Disser2020General, p. 2, `Omega(D)`). -/
theorem exploration_time_ge_depth {k : Nat} {root : V} {φ : Nat → Fin k → V}
    (h : IsMoves G root φ) (hc : G.Connected) {T : Nat} {v : V}
    (hv : v ∈ VisitedBy φ T) : G.dist root v ≤ T := by
  obtain ⟨t, ht, i, rfl⟩ := hv
  exact (dist_le_round h hc t i).trans ht

/-- Counting part: by round `T`, at most `1 + k*T` vertices were visited, so exploring `n`
vertices needs `n ≤ 1 + k*T`, i.e. `T ≥ (n-1)/k` (the `Omega(n/k)` term). -/
theorem exploration_time_mul_ge {k : Nat} {root : V} {φ : Nat → Fin k → V}
    (h : IsMoves G root φ) (T : Nat) (S : Finset V) (hS : ↑S ⊆ VisitedBy φ T) :
    S.card ≤ 1 + k * T := by
  classical
  -- the visited set is the image of times 0..T on agents
  have hsub : S ⊆ insert root ((Finset.Icc 1 T ×ˢ (Finset.univ : Finset (Fin k))).image
      (fun p => φ p.1 p.2)) := by
    intro v hv
    obtain ⟨t, ht, i, hi⟩ := hS hv
    rcases Nat.eq_zero_or_pos t with rfl | hpos
    · rw [h.1 i] at hi; subst hi; simp
    · apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr ⟨(t, i), by simp [Finset.mem_Icc]; omega, hi⟩
  refine (Finset.card_le_card hsub).trans ?_
  refine (Finset.card_insert_le _ _).trans ?_
  have := Finset.card_image_le (s := Finset.Icc 1 T ×ˢ (Finset.univ : Finset (Fin k)))
    (f := fun p => φ p.1 p.2)
  simp only [Finset.card_product, Nat.card_Icc, Finset.card_univ, Fintype.card_fin] at this
  rw [Nat.add_sub_cancel] at this
  rw [Nat.mul_comm k T]
  omega

end Static

end MobilityMatters.Variants.CollaborativeExploration.TreeGlobal
