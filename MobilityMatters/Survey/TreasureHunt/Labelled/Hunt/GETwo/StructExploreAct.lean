module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructCdfs

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l ≥ 2) structure, one Explore action

Piece of hub task 2410 ([Bouchard2023Almost], Lemma 5.3, PDF p.19-24): invariants for `geTwo_structure`.

| source | Lean | status |
|---|---|---|
| an Explore action returns, keeps the invariant and grows the map | `geTwo_exploreAct_inv` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- One Explore action returns to its node, keeps the invariant and grows the map. -/
theorem geTwo_exploreAct_inv (w : GraphAgentInstance) (M0 : Map) (l : ℕ) (s : LEState)
    (u : Fin w.n) (hs : LEInv w M0 s) (hb : 0 ≤ s.1)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ s.2.1.nodes) :
    (exploreAct (D := w.D) l s (obsAt w u)).endAt w u = u ∧
    LEInv w M0 ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1 ∧
    MapGrows s.2.1 ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.2.1 := by
  obtain ⟨hsub, hclosed, hgrows, htrees⟩ := hs
  by_cases hf : s.2.1.freePort (obsAt w u).1 (obsAt w u).2.1 = none
  · have hE : exploreAct (D := w.D) l s (obsAt w u) = .ret s := by simp [exploreAct, hf]
    rw [hE]
    exact ⟨rfl, ⟨hsub, hclosed, hgrows, htrees⟩, MapGrows.refl _⟩
  · have hE : exploreAct (D := w.D) l s (obsAt w u) =
        Prog.bind (cdfs (D := w.D) (l / 2) [] (obsAt w u) s.2.1 s.1) (fun r =>
          .ret (r.1, r.2.1, s.2.2 ++
            [(r.2.2.1, exploreNormalize r.2.2.1 r.2.2.2 (obsAt w u).1 (l / 2))])) := by
      simp only [exploreAct, hf, ite_false]
    obtain ⟨hend, -, hsub', hnodes, E, -, -, -, hedges, -⟩ :=
      cdfs_spec w (l / 2) s.1 hb u s.2.1 hsub hu
    have hraw := cdfs_raw_dart_new w (l / 2) u s.2.1 s.1 (by omega) hsub hu
    dsimp only at hraw
    have hcl := geTwo_cdfs_nodeClosed w (l / 2) u s.2.1 s.1 (by omega) hsub hclosed hu
    have hgr : MapGrows s.2.1
        ((cdfs (D := w.D) (l / 2) [] (obsAt w u) s.2.1 s.1).run w u).1.2.1 :=
      ⟨fun e he => (hedges e).2 (Or.inl he), fun x hx => (hnodes x).2 (Or.inl hx)⟩
    rw [hE]
    simp only [Prog.endAt, Prog.run_bind, Prog.run, List.append_nil]
    refine ⟨hend, ⟨hsub', hcl, hgrows.trans hgr, ?_⟩, hgr⟩
    intro T hT e he
    rcases List.mem_append.1 hT with hT | hT
    · exact hgr.1 e (htrees T hT e he)
    · rw [List.mem_singleton] at hT
      subst hT
      exact (hraw e ((exploreNormalize_sublist _ _ _ _).subset he)).2.1

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
