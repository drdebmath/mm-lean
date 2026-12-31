module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructTourRun
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructTourWalk
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructTrees
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructRoute
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructExploreAct

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: return, map soundness, start ball kept

Piece of hub task 1892 ([Bouchard2023Almost], Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`, PDF p.19-24),
about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| Lemma 5.3 (returns to `s`, `M ⊆ G`, `B_f ⊆ M`), Claim 5.2 (termination) | `geTwo_structure` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-! ## Helpers: tree darts (`geTwo_endAt_bind` is in `StructTourRun`) -/

/-- Every dart of the tree `T` (its edge list together with the reversed darts, `trDarts T`) lies in the edges of the map `M`, provided `M` is sound for `w` (`MapSub w M`) and the tree's own edges are in `M`. The reversed darts are covered by the symmetry of a sound map. -/
theorem geTwo_trDarts_sub (w : GraphAgentInstance) {M : Map} (hM : MapSub w M) {T : Tr}
    (hT : ∀ e ∈ T.2, e ∈ M.edges) {e : ℕ × ℕ × ℕ × ℕ} (he : e ∈ trDarts T) : e ∈ M.edges := by
  simp only [trDarts, List.mem_append, List.mem_map] at he
  rcases he with h | ⟨e', he', rfl⟩
  · exact hT _ h
  · obtain ⟨y, p, hp, rfl⟩ := hM.dart e' (hT e' he')
    have := hM.symm y p (hT _ he')
    convert this using 1
    simp [dartCode, w.G.rev_spec y p hp, cdfs_rev_rev w hp]

/-- One `exploreProg` step at node `v` (tree `T` inside the current map, `v` already a node of the map, invariant `LEInv w M0 s`) ends at `v`, preserves `LEInv w M0`, and the map only grows (`MapGrows`). The proof walks the DFS tour of the tree and applies `geTwo_exploreAct_inv` at each visited node. -/
theorem geTwo_exploreProg_inv (w : GraphAgentInstance) (M0 : Map) (l : ℕ) (T : Tr)
    (v : Fin w.n) (s : LEState) (hs : LEInv w M0 s) (hT : ∀ e ∈ T.2, e ∈ s.2.1.edges)
    (hv : (w.nodeLabel v, w.G.degree v) ∈ s.2.1.nodes) :
    (exploreProg (D := w.D) l T (obsAt w v) s).endAt w v = v ∧
    LEInv w M0 ((exploreProg (D := w.D) l T (obsAt w v) s).run w v).1 ∧
    MapGrows s.2.1 ((exploreProg (D := w.D) l T (obsAt w v) s).run w v).1.2.1 := by
  have hreal : ∀ e ∈ (trMap T (obsAt w v).1).edges, e ∈ s.2.1.edges :=
    fun e he => geTwo_trDarts_sub w hs.sub hT he
  obtain ⟨hwend, hwalk⟩ := geTwo_dfsTour_walk w (trMap T (obsAt w v).1)
    (fun e he => hs.sub.dart e (hreal e he)) v rfl
  have key := geTwo_tour_inv w (exploreAct l) exploreStop
    (fun s' => LEInv w M0 s' ∧ MapGrows s.2.1 s'.2.1)
    (fun u => u = v ∨ ∃ y p, dartCode w y p ∈ (trMap T (obsAt w v).1).edges ∧ u = w.G.nbr y p)
    (by
      intro u s' hu hI hstop
      have hb : 0 ≤ s'.1 := by simpa [exploreStop] using hstop
      have hentry : (w.nodeLabel u, w.G.degree u) ∈ s'.2.1.nodes := by
        rcases hu with rfl | ⟨y, p, hyp, rfl⟩
        · exact hI.2.2 _ hv
        · have hd : dartCode w y p ∈ s'.2.1.edges := hI.2.1 _ (hreal _ hyp)
          exact hI.1.closed _ _ (hI.1.sub.symm y p hd)
      obtain ⟨h1, h2, h3⟩ := geTwo_exploreAct_inv w M0 l s' u hI.1 hb hentry
      exact ⟨h1, h2, hI.2.trans h3⟩)
    _ v s ⟨hs, MapGrows.refl _⟩ hwalk
  exact ⟨key.2.trans hwend, key.1.1, key.1.2⟩

/-- The loop `leLoop l k` started at node `u` (invariant `LEInv w M0 s`, `u` a node of the map) for any fuel `k` ends at `u`, preserves `LEInv w M0` and only grows the map. By induction on `k`: follow a route to a target, explore there, return, merge incomplete trees, and recurse. -/
theorem geTwo_leLoop_inv (w : GraphAgentInstance) (M0 : Map) (l : ℕ) :
    ∀ (k : ℕ) (u : Fin w.n) (s : LEState), LEInv w M0 s →
      (w.nodeLabel u, w.G.degree u) ∈ s.2.1.nodes →
      (leLoop (D := w.D) l k (obsAt w u) s).endAt w u = u ∧
      LEInv w M0 ((leLoop (D := w.D) l k (obsAt w u) s).run w u).1 ∧
      MapGrows s.2.1 ((leLoop (D := w.D) l k (obsAt w u) s).run w u).1.2.1 := by
  intro k
  induction k with
  | zero =>
    intro u s hs _
    exact ⟨rfl, hs, MapGrows.refl _⟩
  | succ k ih =>
    intro u s hs hu
    by_cases hneg : s.1 < 0
    · simp only [leLoop, hneg, ite_true]
      exact ⟨rfl, hs, MapGrows.refl _⟩
    cases ht : leTarget l s.2.1 s.2.2 (obsAt w u).1 with
    | none =>
      simp only [leLoop, hneg, ite_false, ht]
      exact ⟨rfl, hs, MapGrows.refl _⟩
    | some route =>
      obtain ⟨v, hr⟩ := geTwo_leTarget_route w l s.2.1 hs.sub s.2.2 u route ht
      have hf := geTwo_followRoute_spec hr
      simp only at hf
      obtain ⟨f1, f2, -⟩ := hf
      have hP := geTwo_pruneAt_darts l s.2.2 (obsAt w v).1
      have hs1 : LEInv w M0 (s.1, s.2.1, (pruneAt l s.2.2 (obsAt w v).1).1) := by
        refine ⟨hs.sub, hs.closed, hs.grows, fun T hT e he => ?_⟩
        obtain ⟨T0, hT0, he0⟩ := hP.1 T hT e he
        exact hs.trees T0 hT0 e he0
      have hT : ∀ e ∈ (pruneAt l s.2.2 (obsAt w v).1).2.2, e ∈ s.2.1.edges := by
        intro e he
        obtain ⟨T0, hT0, he0⟩ := hP.2 e he
        exact hs.trees T0 hT0 e he0
      have hv := geTwo_route_node w s.2.1 hs.sub hs.closed hr hu
      obtain ⟨e1, e2, e3⟩ := geTwo_exploreProg_inv w M0 l _ v _ hs1 hT hv
      have hg := geTwo_followRoute_spec (geTwo_returnRoute_spec hs.sub hr)
      simp only at hg
      obtain ⟨g1, -, -⟩ := hg
      have hs2 : ∀ s' : LEState, LEInv w M0 s' →
          LEInv w M0 (s'.1, s'.2.1, trMerge (trKeepIncomplete s'.2.1 s'.2.2)) := by
        intro s' h'
        refine ⟨h'.sub, h'.closed, h'.grows, fun T hT e he => ?_⟩
        obtain ⟨T0, hT0, he0⟩ := geTwo_trMerge_darts _ T hT e he
        exact h'.trees T0 (List.mem_filter.mp hT0).1 e he0
      have hu2 := e3.2 _ hu
      obtain ⟨i1, i2, i3⟩ := ih u _ (hs2 _ e2) hu2
      simp only [leLoop, hneg, ite_false, ht]
      refine ⟨?_, ?_, ?_⟩
      · rw [geTwo_endAt_bind, f1, f2]
        rw [geTwo_endAt_bind, e1, geTwo_endAt_bind, g1]
        exact i1
      · rw [Prog.run_bind, f1, f2]
        rw [Prog.run_bind, e1, Prog.run_bind, g1]
        exact i2
      · rw [Prog.run_bind, f1, f2]
        rw [Prog.run_bind, e1, Prog.run_bind, g1]
        exact e3.trans i3

/-- The action `leAct l M0` at node `u` (invariant `LEInv w M0 s`, `u` a node of `M0`) ends at `u` and preserves `LEInv w M0`. Either `M0` has no free port at `u` and nothing happens, or the loop `leLoop` runs (with a fresh singleton tree added when needed) and `geTwo_leLoop_inv` applies. -/
theorem geTwo_leAct_inv (w : GraphAgentInstance) (M0 : Map) (l : ℕ) (s : LEState)
    (u : Fin w.n) (hs : LEInv w M0 s) (hu : (w.nodeLabel u, w.G.degree u) ∈ M0.nodes) :
    (leAct (D := w.D) l M0 s (obsAt w u)).endAt w u = u ∧
    LEInv w M0 ((leAct (D := w.D) l M0 s (obsAt w u)).run w u).1 := by
  unfold leAct
  by_cases h0 : M0.freePort (obsAt w u).1 (obsAt w u).2.1 = none
  · simp only [h0, ite_true]
    exact ⟨rfl, hs⟩
  · simp only [h0, ite_false]
    have hu' := hs.grows.2 _ hu
    split_ifs
    · have h := geTwo_leLoop_inv w M0 l (s.1.toNat + 1) u
        (s.1, s.2.1, s.2.2 ++ [([(obsAt w u).1], [])])
        ⟨hs.sub, hs.closed, hs.grows, fun T hT e he => by
          rcases List.mem_append.mp hT with hT | hT
          · exact hs.trees T hT e he
          · simp only [List.mem_singleton] at hT
            subst hT
            simp at he⟩ hu'
      exact ⟨h.1, h.2.1⟩
    · have h := geTwo_leLoop_inv w M0 l (s.1.toNat + 1) u (s.1, s.2.1, s.2.2) hs hu'
      exact ⟨h.1, h.2.1⟩

/-- The outer tour over the initial map `M` (which represents the ball `B_f`, `Represents w M f`) with starting budget `b` ends at the source `src w` and preserves `LEInv w M`. It combines the pigeonhole and DFS facts for the tour with `geTwo_leAct_inv` at each node of `M`. -/
theorem geTwo_outer_inv (w : GraphAgentInstance) (f l : ℕ) (M : Map) (hM : Represents w M f)
    (b : ℤ) :
    (tour (leAct (D := w.D) l M) exploreStop M (obsAt w (src w)) (b, M, [])).endAt w (src w) =
      src w ∧
    LEInv w M ((tour (leAct (D := w.D) l M) exploreStop M (obsAt w (src w)) (b, M, [])).run w
      (src w)).1 := by
  obtain ⟨N, hNle, hN⟩ := tour_pigeon w M f hM
  obtain ⟨h1, -, -, h4, -⟩ := tour_dfs w M f hM N hN (M.edges.length + 1) [] (src w)
    List.nodup_nil (by simp) (Or.inl rfl) (by simp) (by simp only [List.length_nil]; omega)
  have key := geTwo_tour_inv w (leAct l M) exploreStop (LEInv w M) (BallNode w f)
    (fun u s hu hs _ => geTwo_leAct_inv w M l s u hs (hM.node_mem u hu)) _ (src w) (b, M, [])
    (geTwo_leInv_init w M f hM b) h4
  unfold tour
  rw [hM.root]
  exact ⟨key.2.trans h1, key.1⟩

/-! ## Lemma 5.3: return, `M ⊆ G`, `B_f ⊆ M` -/

/-- GlobalExpansion(l, m) ends at the source, its map is `⊆ G` and contains `B_f`. -/
theorem geTwo_structure (w : GraphAgentInstance) (f l m0 : ℕ) (M : Map)
    (hM : Represents w M f) (hl : 2 ≤ l) (hm : 1 ≤ m0) :
    (geTwoProg w.D (obsAt w (src w)) l m0 M).endAt w (src w) = src w ∧
    MapSub w ((geTwoProg w.D (obsAt w (src w)) l m0 M).run w (src w)).1.2 ∧
    MapContains w ((geTwoProg w.D (obsAt w (src w)) l m0 M).run w (src w)).1.2 f := by
  obtain ⟨hend, hinv⟩ := geTwo_outer_inv w f l M hM (m0 : ℤ)
  have hc := (mapSub_of_represents w M f hM).2
  unfold geTwoProg
  rw [Prog.run_bind]
  refine ⟨?_, ?_, ?_⟩
  · unfold Prog.endAt at hend ⊢
    rw [Prog.run_bind]
    simpa [Prog.run] using hend
  · exact hinv.sub
  · exact ⟨fun v hv => hinv.grows.2 _ (hc.node v hv), fun v p hp => hinv.grows.1 _ (hc.dart v p hp)⟩

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
