module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompDefs
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompTour
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompLeAct

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), answer true: GlobalExpansion's tour: Progress and Claim 5.4 at every boundary node

Piece of hub task 2413 ([Bouchard2023Almost], Lemma 5.3, Claims 5.2 and 5.4, PDF p.19-24): invariants for `geTwo_true`.

| source | Lean | status |
|---|---|---|
| GlobalExpansion's tour: Progress and Claim 5.4 at every boundary node | `geTwo_comp_outer` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

theorem geTwo_comp_outer (w : GraphAgentInstance) (f l m0 : ℕ) (M : Map) (hM : Represents w M f)
    (hl : 2 ≤ l) :
    Progress w ((m0 : ℤ), M, [])
      ((tour (leAct (D := w.D) l M) exploreStop M (obsAt w (src w)) ((m0 : ℤ), M, [])).run w
        (src w)).1
      ((tour (leAct (D := w.D) l M) exploreStop M (obsAt w (src w)) ((m0 : ℤ), M, [])).run w
        (src w)).2 ∧
    ∀ v, BallNode w f v → w.H.dist (src w) v = f →
      0 ≤ ((tour (leAct (D := w.D) l M) exploreStop M (obsAt w (src w)) ((m0 : ℤ), M, [])).run w
        (src w)).1.1 →
      OutRecorded w f l v
        ((tour (leAct (D := w.D) l M) exploreStop M (obsAt w (src w)) ((m0 : ℤ), M, [])).run w
          (src w)).1.2.1 := by
  classical
  have htour : tour (leAct (D := w.D) l M) exploreStop M (obsAt w (src w)) ((m0 : ℤ), M, []) =
      runTour (leAct (D := w.D) l M) exploreStop
        (dfsTour M (M.edges.length + 1) [] (w.nodeLabel (src w))).1
        (obsAt w (src w)) ((m0 : ℤ), M, []) := by
    simp only [tour, hM.root]
  rw [htour]
  obtain ⟨N, hNle, hN⟩ := tour_pigeon w M f hM
  obtain ⟨-, h2, -, h4, -, -, h7, h8⟩ :=
    tour_dfs w M f hM N hN (M.edges.length + 1) [] (src w) List.nodup_nil (by simp)
      (Or.inl rfl) (by simp) (by simp only [List.length_nil]; omega)
  rw [List.append_nil] at h2
  have hmemL : ∀ z : Fin w.n,
      w.nodeLabel z ∈ (dfsTour M (M.edges.length + 1) [] (w.nodeLabel (src w))).2 →
      z ∈ (tourWalk w (dfsTour M (M.edges.length + 1) [] (w.nodeLabel (src w))).1
        (src w)).1 := by
    intro z hz
    rw [h2] at hz
    obtain ⟨z', hz', hzz⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    rw [← w.nodeLabel.injective hzz]
    exact hz'
  have hcomp := tour_complete w hM _ h7 (fun z hz e he hez => h8 z (hmemL z hz) e he hez)
  let A : Fin w.n → Prop := fun x => (w.nodeLabel x, w.G.degree x) ∈ M.nodes
  let I : LEState → Prop := fun s => LEInv w M s ∧ TreeCover w A s
  let Done : Fin w.n → LEState → Prop := fun v s =>
    s.1 < 0 ∨ (w.H.dist (src w) v = f → OutRecorded w f l v s.2.1)
  have hstop : ∀ u s, I s → exploreStop s = true → Done u s := by
    intro u s _ h
    exact Or.inl (by simpa [exploreStop] using h)
  have hkeep : ∀ u s s' t, I s → Done u s → Progress w s s' t → Done u s' := by
    intro u s s' t _ hd hP
    rcases hd with h | h
    · exact Or.inl (lt_of_le_of_lt hP.1 h)
    · right
      intro hvf x p h1 h3 h5 h6
      exact hP.2.1.1 _ (h hvf x p h1 h3 h5 h6)
  have hact : ∀ u s, BallNode w f u → I s → exploreStop s = false →
      (leAct (D := w.D) l M s (obsAt w u)).endAt w u = u ∧
      I ((leAct (D := w.D) l M s (obsAt w u)).run w u).1 ∧
      Progress w s ((leAct (D := w.D) l M s (obsAt w u)).run w u).1
        ((leAct (D := w.D) l M s (obsAt w u)).run w u).2 ∧
      Done u ((leAct (D := w.D) l M s (obsAt w u)).run w u).1 := by
    intro u s hu hs hst
    have hb : 0 ≤ s.1 := by
      have : ¬ s.1 < 0 := by simpa [exploreStop] using hst
      omega
    obtain ⟨e1, e2⟩ := geTwo_leAct_inv w M l s u hs.1 (hM.node_mem u hu)
    obtain ⟨c1, c2, c3⟩ := geTwo_comp_leAct w f l M hM hl s u hs.1 hs.2 hb hu
    refine ⟨e1, ⟨e2, c1⟩, c2, ?_⟩
    by_cases hneg : ((leAct (D := w.D) l M s (obsAt w u)).run w u).1.1 < 0
    · exact Or.inl hneg
    · exact Or.inr fun hvf => c3 hvf (by omega)
  have hI0 : I ((m0 : ℤ), M, []) :=
    ⟨geTwo_leInv_init w M f hM _, fun v hv => Or.inr hv.1⟩
  have key := geTwo_tour_progress w (leAct (D := w.D) l M) exploreStop I (BallNode w f)
    (Progress w) Done (fun s => Progress.refl w s)
    (fun _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h ht => h.weaken ht)
    hstop hkeep hact _ (src w) ((m0 : ℤ), M, []) hI0 h4
  refine ⟨key.2.2.1, fun v hv hvf hb => ?_⟩
  rcases key.2.2.2 v (hmemL v (hcomp v hv)) with h | h
  · exact absurd hb (not_le.mpr h)
  · exact h hvf

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
