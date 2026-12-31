module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l ≥ 2) structure, invariant definitions and start state

Piece of hub task 2410 ([Bouchard2023Almost], Lemma 5.3, PDF p.19-24): invariants for `geTwo_structure`.

| source | Lean | status |
|---|---|---|
| invariant of LocalExpansion states | `NodeClosed`, `MapGrows`, `TreesIn`, `LEInv` | DEFINED |
| start state `(m, B_f, [])` | `geTwo_leInv_init` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- Every recorded dart has the node entry of its source in the map. -/
def NodeClosed (w : GraphAgentInstance) (M : Map) : Prop :=
  ∀ v p, dartCode w v p ∈ M.edges → (w.nodeLabel v, w.G.degree v) ∈ M.nodes

/-- The map `M'` keeps every dart and every node entry of `M`. -/
def MapGrows (M M' : Map) : Prop :=
  (∀ e ∈ M.edges, e ∈ M'.edges) ∧ (∀ x ∈ M.nodes, x ∈ M'.nodes)

/-- Every dart of every tree of `Ts` is a recorded dart of `M`. -/
def TreesIn (M : Map) (Ts : List Tr) : Prop := ∀ T ∈ Ts, ∀ e ∈ T.2, e ∈ M.edges

/-- The invariant of a LocalExpansion state, relative to the start map `M0`. -/
structure LEInv (w : GraphAgentInstance) (M0 : Map) (s : LEState) : Prop where
  sub : MapSub w s.2.1
  closed : NodeClosed w s.2.1
  grows : MapGrows M0 s.2.1
  trees : TreesIn s.2.1 s.2.2

/-- `MapGrows` is reflexive: a map keeps all of its own darts and node entries. -/
theorem MapGrows.refl (M : Map) : MapGrows M M := ⟨fun _ h => h, fun _ h => h⟩

/-- `MapGrows` is transitive: if the second map keeps every dart and node entry of the first, and the third keeps those of the second, then the third keeps those of the first. -/
theorem MapGrows.trans {M M' M'' : Map} (h : MapGrows M M') (h' : MapGrows M' M'') :
    MapGrows M M'' := ⟨fun e he => h'.1 e (h.1 e he), fun x hx => h'.2 x (h.2 x hx)⟩

/-- The start state of GlobalExpansion satisfies the invariant. -/
theorem geTwo_leInv_init (w : GraphAgentInstance) (M : Map) (f : ℕ) (hM : Represents w M f)
    (b : ℤ) : LEInv w M (b, M, []) := by
  refine ⟨(mapSub_of_represents w M f hM).1, ?_, MapGrows.refl M, ?_⟩
  · intro v p h
    obtain ⟨u, q, hq, he⟩ := hM.mem_dart _ h
    obtain ⟨rfl, rfl⟩ := cdfs_dartCode_inj w he
    exact hM.node_mem _ (Or.inr ⟨_, hq⟩)
  · intro T hT
    simp at hT

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
