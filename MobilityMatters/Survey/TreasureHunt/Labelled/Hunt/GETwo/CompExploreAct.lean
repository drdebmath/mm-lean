module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompDefs
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructExploreAct

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), answer true: one Explore action keeps TreeCover and Progress, and spends budget

Piece of hub task 2413 ([Bouchard2023Almost], Lemma 5.3, Claims 5.2 and 5.4, PDF p.19-24): invariants for `geTwo_true`.

| source | Lean | status |
|---|---|---|
| one Explore action keeps TreeCover and Progress, and spends budget | `geTwo_comp_exploreAct` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- A port with no free port keeps none when the darts only grow. -/
theorem compExplore_freePort_mono {M M' : Map} (h : ∀ e ∈ M.edges, e ∈ M'.edges) (x d : ℕ)
    (hf : M.freePort x d = none) : M'.freePort x d = none := by
  unfold Map.freePort at *
  rw [List.find?_eq_none] at *
  intro p hp
  have h1 := hf p hp
  have h2 : M.hasDart x p = true := by
    cases hh : M.hasDart x p
    · rw [hh] at h1; exact absurd rfl h1
    · rfl
  simp [cdfs_hasDart_mono h h2]

theorem geTwo_comp_exploreAct (w : GraphAgentInstance) (M0 : Map) (l : ℕ) (A : Fin w.n → Prop)
    (s : LEState) (u : Fin w.n) (hs : LEInv w M0 s) (hc : TreeCover w A s) (hb : 0 ≤ s.1)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ s.2.1.nodes) :
    TreeCover w A ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1 ∧
    Progress w s ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1
      ((exploreAct (D := w.D) l s (obsAt w u)).run w u).2 ∧
    (2 ≤ l → s.2.1.freePort (w.nodeLabel u) (w.G.degree u) ≠ none →
      ((exploreAct (D := w.D) l s (obsAt w u)).run w u).1.1 < s.1) := by
  obtain ⟨-, -, hgr⟩ := geTwo_exploreAct_inv w M0 l s u hs hb hu
  by_cases hf : s.2.1.freePort (obsAt w u).1 (obsAt w u).2.1 = none
  · have hE : exploreAct (D := w.D) l s (obsAt w u) = .ret s := by simp [exploreAct, hf]
    rw [hE]
    simp only [Prog.run]
    exact ⟨hc, Progress.refl w s, fun _ hne => absurd hf hne⟩
  · have hE : exploreAct (D := w.D) l s (obsAt w u) =
        Prog.bind (cdfs (D := w.D) (l / 2) [] (obsAt w u) s.2.1 s.1) (fun r =>
          .ret (r.1, r.2.1, s.2.2 ++
            [(r.2.2.1, exploreNormalize r.2.2.1 r.2.2.2 (obsAt w u).1 (l / 2))])) := by
      simp only [exploreAct, hf, ite_false]
    obtain ⟨hle, hnew⟩ := geTwo_cdfs_newNodes w (l / 2) u s.2.1 s.1 (by omega) hs.sub hu
    rw [hE] at hgr ⊢
    simp only [Prog.run_bind, Prog.run, List.append_nil] at hgr ⊢
    refine ⟨?_, ⟨hle, hgr, fun v hv => ?_⟩, fun hl _ =>
      geTwo_explore_decrease w u s.2.1 (l / 2) s.1 (by omega) hb hs.sub hu hf⟩
    · intro v ⟨hvn, hvf⟩
      rcases hnew v hvn with hold | ⟨_, hlab⟩
      · have hvf' : s.2.1.freePort (w.nodeLabel v) (w.G.degree v) ≠ none := fun h0 =>
          hvf (compExplore_freePort_mono hgr.1 _ _ h0)
        rcases hc v ⟨hold, hvf'⟩ with h | h
        · left
          simp only [treeLabels, List.flatMap_append] at h ⊢
          exact List.mem_append_left _ h
        · exact Or.inr h
      · left
        simp only [treeLabels, List.flatMap_append, List.mem_append]
        right
        simpa using hlab
    · rcases hnew v hv with h | ⟨ht, _⟩
      · exact Or.inl h
      · exact Or.inr ht

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
