module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation
public import Mathlib.Data.Finset.Image

@[expose] public section

/-!
# Map construction: the graphs, the maps and the goal of the family

The survey's family `map-construction`, variant `team` ("Identical agents with whiteboards"):
`k` identical agents, dispersed on the nodes of an anonymous graph with `n` nodes, must each
build the **same labelled map** of the graph ([Das2007Map], the *Labelled Map Construction*
problem, LMC).  This file gives the graphs, the maps and the goal; the engine (agents,
whiteboards, asynchronous executions) and the model are `Survey/MapConstruction/Model.lean`
(hub task 94).

## Source → Lean

| [Das2007Map] | Lean | status |
|---|---|---|
| §2.1 p.37: "a simple undirected connected graph G = (V, E) having n = \|V\| nodes"; nodes anonymous; "the edges incident to a node … are locally labelled with distinct port numbers", "totally arbitrary", labels `1, …, d(u)` | `MapGraph n`: nodes `Fin n` (names never shown to the agents, see the model), ports `0, …, deg v - 1` (the paper's `1, …, d(u)`, shifted by one), `inv` (an edge has a label at each end), `noLoop`, `simple`, `connected` | definition |
| §2.2 p.38, LMC: "each agent obtains a labelled map of the graph, (with the initial position of this agent marked in it) such that the label assigned to any particular node is the same in all the maps" | `LabelledMap`, `Represents`, `LMC` | definition |

`Represents G f h m`: the map `m` is the graph `G` with its nodes renamed by the labelling `f`
(injective: a map names distinct nodes distinctly), ports and the port at the far end kept,
and the node `h` (the agent's homebase) marked as `m.home`.  `LMC G home maps`: **one** labelling
`f` for all agents, under which every agent's map represents `G` with its own homebase marked:
"the label assigned to any particular node is the same in all the maps".

The introduction (p.35) adds "the problem is solved when each agent returns to its homebase
and outputs such a map"; the formal definition of §2.2 does not ask for the return, and the
goal here follows §2.2 (a return costs at most the moves of the agent's own path back).
-/

namespace MobilityMatters.Survey.MapConstruction

/-- **A simple undirected connected port-labelled graph** on the nodes `Fin n`
([Das2007Map] §2.1 p.37).  `port v p = some (u, q)`: the port `p` of `v` leads to `u`, where the
edge has the port `q`. -/
structure MapGraph (n : ℕ) where
  /-- the degree of each node -/
  deg : Fin n → ℕ
  /-- the neighbour reached through each port, and the port of the edge at that neighbour -/
  port : Fin n → ℕ → Option (Fin n × ℕ)
  /-- exactly the ports `0, …, deg v - 1` exist at `v` -/
  exists_port : ∀ v p, (port v p).isSome ↔ p < deg v
  /-- an edge is undirected: its far end leads back through the port it was entered by -/
  inv : ∀ v p u q, port v p = some (u, q) → port u q = some (v, p)
  /-- the graph is simple: no loop -/
  noLoop : ∀ v p u q, port v p = some (u, q) → u ≠ v
  /-- the graph is simple: no two ports of a node lead to the same neighbour -/
  simple : ∀ v p p' u q q', port v p = some (u, q) → port v p' = some (u, q') → p = p'
  /-- the graph is connected -/
  connected : ∀ u v : Fin n, Relation.ReflTransGen (fun a b => ∃ p q, port a p = some (b, q)) u v

/-- **A labelled map**, the output of an agent: node labels in `ℕ`, the degree and the ports of
each label, and the label of the agent's homebase. -/
structure LabelledMap where
  /-- the labels of the nodes of the map -/
  nodes : Finset ℕ
  /-- the degree of each label -/
  deg : ℕ → ℕ
  /-- the label reached through each port, and the port at the far end -/
  port : ℕ → ℕ → Option (ℕ × ℕ)
  /-- the label of the agent's own homebase (the initial position marked in the map) -/
  home : ℕ

/-- The map `m` **represents** the graph `G` under the node labelling `f`, with the node `h`
marked as the agent's homebase: same nodes, degrees and ports, up to the names `f`. -/
def Represents {n : ℕ} (G : MapGraph n) (f : Fin n → ℕ) (h : Fin n) (m : LabelledMap) : Prop :=
  m.nodes = Finset.univ.image f ∧
  (∀ v, m.deg (f v) = G.deg v) ∧
  (∀ v p, m.port (f v) p = (G.port v p).map (fun e => (f e.1, e.2))) ∧
  m.home = f h

/-- **Labelled Map Construction is solved** ([Das2007Map] §2.2 p.38): one injective labelling of
the nodes under which the map of every agent `i` represents the graph, with the agent's homebase
`home i` marked. -/
def LMC {n k : ℕ} (G : MapGraph n) (home : Fin k → Fin n) (maps : Fin k → LabelledMap) : Prop :=
  ∃ f : Fin n → ℕ, Function.Injective f ∧ ∀ i, Represents G f (home i) (maps i)

/-! ## A star: a connected simple graph on every number of nodes -/

/-- The **star** on `Fin n`: node `0` is joined to every other node; its port `p` leads to the
node `p + 1`, and the only port of a node `v ≠ 0` leads back to `0`, entering it by `v - 1`. -/
def starPort (n : ℕ) (v : Fin n) (p : ℕ) : Option (Fin n × ℕ) :=
  if v.val = 0 then (if h : p + 1 < n then some (⟨p + 1, h⟩, 0) else none)
  else if p = 0 then some (⟨0, by have := v.isLt; omega⟩, v.val - 1) else none

theorem starPort_some {n : ℕ} {v : Fin n} {p : ℕ} {u : Fin n} {q : ℕ}
    (h : starPort n v p = some (u, q)) :
    (v.val = 0 ∧ u.val = p + 1 ∧ q = 0) ∨ (v.val ≠ 0 ∧ p = 0 ∧ u.val = 0 ∧ q = v.val - 1) := by
  unfold starPort at h
  by_cases hv : v.val = 0
  · rw [ite_eq_left hv] at h
    by_cases hp : p + 1 < n
    · rw [dite_eq_left hp] at h
      cases h
      exact Or.inl ⟨hv, rfl, rfl⟩
    · rw [dite_eq_right hp] at h
      cases h
  · rw [ite_eq_right hv] at h
    by_cases hp : p = 0
    · rw [ite_eq_left hp] at h
      cases h
      exact Or.inr ⟨hv, hp, rfl, rfl⟩
    · rw [ite_eq_right hp] at h
      cases h

/-- The star on `Fin n` is a `MapGraph`. -/
def star (n : ℕ) : MapGraph n where
  deg v := if v.val = 0 then n - 1 else 1
  port := starPort n
  exists_port v p := by
    unfold starPort
    by_cases hv : v.val = 0
    · simp only [hv, ite_true]
      by_cases hp : p + 1 < n
      · simp only [hp, dite_eq_left, Option.isSome_some, true_iff]; omega
      · simp only [hp, dite_eq_right, not_false_eq_true, Option.isSome_none, Bool.false_eq_true,
          false_iff]; omega
    · simp only [hv, ite_false]
      by_cases hp : p = 0
      · simp [hp]
      · simp only [hp, ite_false, Option.isSome_none, Bool.false_eq_true, false_iff]; omega
  inv v p u q h := by
    rcases starPort_some h with ⟨hv, hu, hq⟩ | ⟨hv, hp, hu, hq⟩
    · subst hq
      have hu0 : u.val ≠ 0 := by omega
      unfold starPort
      rw [ite_eq_right hu0, ite_eq_left rfl]
      congr 2
      · exact Fin.ext hv.symm
      · omega
    · subst hp
      unfold starPort
      rw [ite_eq_left hu]
      have hlt : q + 1 < n := by have := v.isLt; omega
      rw [dite_eq_left hlt]
      congr 2
      exact Fin.ext (by simp; omega)
  noLoop v p u q h := by
    rcases starPort_some h with ⟨hv, hu, -⟩ | ⟨hv, -, hu, -⟩
    · intro e; subst e; omega
    · intro e; subst e; exact hv hu
  simple v p p' u q q' h h' := by
    rcases starPort_some h with ⟨hv, hu, -⟩ | ⟨hv, hp, -, -⟩ <;>
      rcases starPort_some h' with ⟨hv', hu', -⟩ | ⟨hv', hp', -, -⟩ <;> omega
  connected u v := by
    have hn : 0 < n := by have := u.isLt; omega
    let c : Fin n := ⟨0, hn⟩
    have toC : ∀ x : Fin n, Relation.ReflTransGen
        (fun a b => ∃ p q, starPort n a p = some (b, q)) x c := by
      intro x
      by_cases hx : x.val = 0
      · have : x = c := Fin.ext hx
        rw [this]
      · refine Relation.ReflTransGen.single ⟨0, x.val - 1, ?_⟩
        unfold starPort
        rw [ite_eq_right hx, ite_eq_left rfl]
    have fromC : ∀ x : Fin n, Relation.ReflTransGen
        (fun a b => ∃ p q, starPort n a p = some (b, q)) c x := by
      intro x
      by_cases hx : x.val = 0
      · have : x = c := Fin.ext hx
        rw [this]
      · refine Relation.ReflTransGen.single ⟨x.val - 1, 0, ?_⟩
        unfold starPort
        have hlt : x.val - 1 + 1 < n := by have := x.isLt; omega
        rw [ite_eq_left rfl, dite_eq_left hlt]
        congr 2
        exact Fin.ext (by simp; omega)
    exact (toC u).trans (fromC v)

end MobilityMatters.Survey.MapConstruction
