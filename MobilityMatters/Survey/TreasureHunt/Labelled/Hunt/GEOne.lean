module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Trim
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Tour
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Cdfs

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(1, m)` (Lemma 5.3, case `l = 1`)

Piece of hub task 1876 ([Bouchard2023Almost], Algorithm 4 with `l = 1`, PDF p.13; proof PDF p.19,
"the easiest case where l = 1"). The returned map is not trimmed (task 1876 trims it):
it is `⊆ G`, contains `B_f`, and contains `B_{f+1}` when the answer is `true`.

The program `geProg` walks the DFS traversal of `M = B_f(G, s)` (`tour`) and runs `CDFS(1, b)`
(`cdfs 1`) at every node of `B_f` with one global bound `b`, skipping once `b < 0`; it answers
`b ≥ 0`. The bound starts at `m0` (`m = some m0`), or at `D · |M.nodes|` (`m = none`), which no run
can exhaust (each explored dart is a free port of a node of `B_f`), so that case is `CDFS(1, deg)`
at every node.

| source | Lean | status |
|---|---|---|
| Lemma 5.3 for `l = 1` (`m = ⊥` or `m ≠ ⊥`) | `exists_geOne` | PROVED |
| the explored edges are new edges of `B_{f+1}` | `ge_count` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The action at a node: `CDFS(1, b)` with the current bound and map. -/
def geAct {D : ℕ} (s : ℤ × Map) (o : Obs) : Prog D (ℤ × Map) :=
  Prog.bind (cdfs (D := D) 1 [] o s.2 s.1) fun r => .ret (r.1, r.2.1)

/-- Skip the remaining nodes once the bound is negative. -/
def geStop (s : ℤ × Map) : Bool := decide (s.1 < 0)

/-- The initial bound: `m0`, or `D · |M.nodes|` (never exhausted) when `m = ⊥`. -/
def geBound (D : ℕ) (m : Option ℕ) (M : Map) : ℤ :=
  match m with
  | none => ((D * M.nodes.length : ℕ) : ℤ)
  | some m0 => (m0 : ℤ)

/-- **`GlobalExpansion(1, m)`** (Algorithm 4 with `l = 1`) from the source observed as `o`. -/
def geProg (D : ℕ) (o : Obs) (m : Option ℕ) (M : Map) : Prog D (Bool × Map) :=
  Prog.bind (tour (D := D) geAct geStop M o (geBound D m M, M)) fun s =>
    .ret (decide (0 ≤ s.1), s.2)

/-! ## `CDFS(1, b)` returns to its node, and the targets of its new darts -/

/-- One step of the `CDFS(1, b)` loop at `u` along a free port `p`. If the recursive tail result `(R, N)` returns to `u` and every edge of `N` is an edge of the map extended by the dart `p`, or carries the label of `u`, or of a node visited in `R`, then after moving to the neighbour and back the walk still ends at `u`, and every edge of `N` is an edge of `M`, carries the label of `u`, or the label of a node of the extended walk. -/
theorem ge_step (w : GraphAgentInstance) (u : Fin w.n) (M : Map) (p : ℕ) (hp : p < w.D)
    (hpd : p < w.G.degree u) {X : Type} (R : X × List (Fin w.n)) (N : Map)
    (h : (R.2.getLast?).getD u = u ∧ ∀ d ∈ N.edges,
      d ∈ (M.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))).edges ∨
        d.2.2.1 = w.nodeLabel u ∨ ∃ x ∈ R.2, d.2.2.1 = w.nodeLabel x) :
    ((w.G.nbr u ⟨p, hp⟩ :: u :: R.2).getLast?).getD u = u ∧ ∀ d ∈ N.edges,
      d ∈ M.edges ∨ d.2.2.1 = w.nodeLabel u ∨
        ∃ x ∈ w.G.nbr u ⟨p, hp⟩ :: u :: R.2, d.2.2.1 = w.nodeLabel x := by
  refine ⟨?_, ?_⟩
  · rw [getLast?_cons_getD, getLast?_cons_getD]; exact h.1
  · intro d hd
    rcases h.2 d hd with h1 | h1 | ⟨x, hx, he⟩
    · rw [cdfs_addEdge_edges w M u p hp hpd] at h1
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at h1
      rcases h1 with h1 | h1 | h1
      · exact Or.inl h1
      · subst h1
        exact Or.inr (Or.inr ⟨w.G.nbr u ⟨p, hp⟩, List.mem_cons.2 (Or.inl rfl), rfl⟩)
      · subst h1
        refine Or.inr (Or.inl ?_)
        show w.nodeLabel (w.G.nbr (w.G.nbr u ⟨p, hp⟩) (w.G.rev u ⟨p, hp⟩)) = w.nodeLabel u
        rw [w.G.rev_spec u ⟨p, hp⟩ hpd]
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx), he⟩)

/-- Invariant of the `CDFS` loop with recursive calls `CDFS(0, ·)`, by induction on the fuel `k`. From the node `u`, the walk of `cdfsLoop` ends at `u`, and every edge of the resulting map is an edge of the input map `M`, carries the label of `u`, or the label of a node visited. -/
theorem ge_loop1 (w : GraphAgentInstance) (mk : List ℕ) (u : Fin w.n) :
    ∀ (k : ℕ) (M : Map) (b : ℤ) (T : Tr),
      (((cdfsLoop (D := w.D) (fun o' mk' M' b' => cdfs 0 mk' o' M' b') mk (obsAt w u) k M b
        T).run w u).2.getLast?).getD u = u ∧
      ∀ d ∈ ((cdfsLoop (D := w.D) (fun o' mk' M' b' => cdfs 0 mk' o' M' b') mk (obsAt w u) k M b
        T).run w u).1.2.1.edges,
        d ∈ M.edges ∨ d.2.2.1 = w.nodeLabel u ∨
          ∃ x ∈ ((cdfsLoop (D := w.D) (fun o' mk' M' b' => cdfs 0 mk' o' M' b') mk (obsAt w u) k
            M b T).run w u).2, d.2.2.1 = w.nodeLabel x := by
  intro k
  induction k with
  | zero =>
    intro M b T
    simp only [cdfsLoop, Prog.run]
    exact ⟨rfl, fun d hd => Or.inl hd⟩
  | succ k ih =>
    intro M b T
    by_cases hneg : b < 0
    · simp only [cdfsLoop, hneg, ite_true, Prog.run]
      exact ⟨rfl, fun d hd => Or.inl hd⟩
    have hfpdef : M.freePort (obsAt w u).1 (obsAt w u).2.1 =
        M.freePort (w.nodeLabel u) (w.G.degree u) := rfl
    rcases hfp : M.freePort (w.nodeLabel u) (w.G.degree u) with _ | p
    · simp only [cdfsLoop, hneg, ite_false, hfpdef, hfp, Prog.run]
      exact ⟨rfl, fun d hd => Or.inl hd⟩
    obtain ⟨hpd, _⟩ := cdfs_freePort_some hfp
    have hp : p < w.D := lt_of_lt_of_le hpd (w.G.degree_le u)
    have hq : (obsAt w u).2.2.getD p 0 < w.D := by
      rw [cdfs_obs_getD w u p hp]; exact (w.G.rev u ⟨p, hp⟩).isLt
    have hqf : (⟨(obsAt w u).2.2.getD p 0, hq⟩ : Fin w.D) = w.G.rev u ⟨p, hp⟩ :=
      Fin.ext (cdfs_obs_getD w u p hp)
    have hback := w.G.rev_spec u ⟨p, hp⟩ hpd
    simp only [cdfsLoop, hneg, ite_false, hfpdef, hfp, hp, dite_true, Prog.run, hq, hqf]
    by_cases hm : (obsAt w (w.G.nbr u ⟨p, hp⟩)).1 ∈ mk
    · simp only [hm, ite_true, Prog.run, hback]
      exact ge_step w u M p hp hpd _ _ (ih _ _ _)
    · simp only [hm, ite_false, cdfs, Prog.bind, Prog.run, hback]
      exact ge_step w u M p hp hpd _ _ (ih _ _ _)

/-- `CDFS(1, b)` run from `u` with an empty mark list returns to `u`, and every edge of its output map is an edge of `M`, has the label of `u`, or the label of a visited node. This is `ge_loop1` for the top-level call. -/
theorem ge_cdfs1 (w : GraphAgentInstance) (u : Fin w.n) (M : Map) (b : ℤ) :
    ((((cdfs (D := w.D) 1 [] (obsAt w u) M b).run w u).2.getLast?).getD u = u) ∧
    ∀ d ∈ ((cdfs (D := w.D) 1 [] (obsAt w u) M b).run w u).1.2.1.edges,
      d ∈ M.edges ∨ d.2.2.1 = w.nodeLabel u ∨
        ∃ x ∈ ((cdfs (D := w.D) 1 [] (obsAt w u) M b).run w u).2, d.2.2.1 = w.nodeLabel x :=
  ge_loop1 w _ u _ M b _

/-- Running the tour action `geAct` at `v` gives the pair (new bound, new map) of the underlying `CDFS(1, b)` run, together with the same walk. -/
theorem ge_act_run (w : GraphAgentInstance) (s : ℤ × Map) (v : Fin w.n) :
    (geAct (D := w.D) s (obsAt w v)).run w v =
      ((((cdfs (D := w.D) 1 [] (obsAt w v) s.2 s.1).run w v).1.1,
        ((cdfs (D := w.D) 1 [] (obsAt w v) s.2 s.1).run w v).1.2.1),
        ((cdfs (D := w.D) 1 [] (obsAt w v) s.2 s.1).run w v).2) := by
  simp only [geAct, Prog.run_bind, Prog.run, List.append_nil]

/-- The tour action `geAct` ends at the node `v` where it started, for every bound and map (from `ge_act_run` and `ge_cdfs1`). -/
theorem ge_act_end (w : GraphAgentInstance) (s : ℤ × Map) (v : Fin w.n) :
    (geAct (D := w.D) s (obsAt w v)).endAt w v = v := by
  unfold Prog.endAt
  rw [ge_act_run]
  exact (ge_cdfs1 w v s.2 s.1).1

/-! ## Free ports -/

/-- If the map `M` has no free port at label `x` with degree `d`, then every port `p < d` of `x` already carries a dart of `M`. -/
theorem ge_hasDart_of_none {M : Map} {x d p : ℕ} (h : M.freePort x d = none) (hp : p < d) :
    M.hasDart x p = true := by
  unfold Map.freePort at h
  rw [List.find?_eq_none] at h
  have := h p (List.mem_range.2 hp)
  simpa using this

/-- Free ports are monotone: if every edge of `M` is an edge of `M'` and `M` has no free port at `x` with degree `d`, then neither has `M'`. -/
theorem ge_freePort_mono {M M' : Map} (h : ∀ e ∈ M.edges, e ∈ M'.edges) {x d : ℕ}
    (hf : M.freePort x d = none) : M'.freePort x d = none := by
  unfold Map.freePort
  rw [List.find?_eq_none]
  intro p hp
  have := cdfs_hasDart_mono h (ge_hasDart_of_none hf (List.mem_range.1 hp))
  simp [this]

/-! ## The actions along the tour -/

/-- Invariant of the actions along the tour. Folding `geAct` over a list `L` of nodes (stopping once the bound is negative) from a state with bound `≥ -1`, a sub-map of the graph, and nodes of `L` already in the map, yields a sub-map that keeps the old nodes and contains the nodes visited. The bound stays `≥ -1`; if it is `≥ 0`, every node of `L` has no free port. Each new edge is old, or has the label of a visited node or of a node of `L`. Finally there is a list `E` of explored darts, good for the old and new maps, starting in `L`, with walk length `2 * |E|` and bound `s.1 - |E|`. -/
theorem ge_fold (w : GraphAgentInstance) :
    ∀ (L : List (Fin w.n)) (s : ℤ × Map), (-1 : ℤ) ≤ s.1 → MapSub w s.2 →
    (∀ v ∈ L, (w.nodeLabel v, w.G.degree v) ∈ s.2.nodes) →
    ∀ F, actFold w (geAct (D := w.D)) geStop L s = F →
    MapSub w F.1.2 ∧ (∀ x ∈ s.2.nodes, x ∈ F.1.2.nodes) ∧
    (∀ x ∈ F.2.2, (w.nodeLabel x, w.G.degree x) ∈ F.1.2.nodes) ∧ (-1 : ℤ) ≤ F.1.1 ∧
    (0 ≤ F.1.1 → ∀ v ∈ L, F.1.2.freePort (w.nodeLabel v) (w.G.degree v) = none) ∧
    (∀ d ∈ F.1.2.edges, d ∈ s.2.edges ∨ (∃ x ∈ F.2.2, d.2.2.1 = w.nodeLabel x) ∨
      ∃ x ∈ L, d.2.2.1 = w.nodeLabel x) ∧
    ∃ E : List (Fin w.n × Fin w.D), EGood w E s.2 F.1.2 ∧ (∀ e ∈ E, e.1 ∈ L) ∧
      F.2.1 = 2 * E.length ∧ F.1.1 = s.1 - E.length := by
  intro L
  induction L with
  | nil =>
    intro s hs hsub _ F hF
    simp only [actFold] at hF
    subst hF
    exact ⟨hsub, fun x hx => hx, by simp, hs, by simp, fun d hd => Or.inl hd, [],
      EGood.nil w _, by simp, rfl, by simp⟩
  | cons v L ih =>
    intro s hs hsub hnode F hF
    by_cases hst : geStop s = true
    · have hneg : s.1 < 0 := by simpa [geStop] using hst
      have hF' : actFold w (geAct (D := w.D)) geStop (v :: L) s =
          actFold w (geAct (D := w.D)) geStop L s := by
        simp only [actFold, hst, ite_true]
      rw [hF'] at hF
      obtain ⟨i1, i2, i3, i4, _, i6, E, hE, hEL, hk, hb⟩ :=
        ih s hs hsub (fun v' hv' => hnode v' (List.mem_cons_of_mem _ hv')) F hF
      refine ⟨i1, i2, i3, i4, fun h0 => absurd h0 (by omega), ?_, E, hE,
        fun e he => List.mem_cons_of_mem _ (hEL e he), hk, hb⟩
      intro d hd
      rcases i6 d hd with h | h | ⟨x, hx, he⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨x, List.mem_cons_of_mem _ hx, he⟩)
    · have hge : 0 ≤ s.1 := by
        have : ¬ s.1 < 0 := by simpa [geStop] using hst
        omega
      rw [tour_actFold_cons, ite_eq_right_of_eq_false _ _ (eq_false hst), ge_act_run] at hF
      subst hF
      set R := (cdfs (D := w.D) 1 [] (obsAt w v) s.2 s.1).run w v with hR
      obtain ⟨_, _, hsub1, hnodes1, E1, hE1, hnd1, hrv1, hed1, hlen1, hb1, hlow1, hfp1⟩ :=
        cdfs_spec w 1 s.1 hge v s.2 hsub (hnode v (List.mem_cons.2 (Or.inl rfl)))
      obtain ⟨_, htg⟩ := ge_cdfs1 w v s.2 s.1
      have hnodeL : ∀ v' ∈ L, (w.nodeLabel v', w.G.degree v') ∈ (R.1.1, R.1.2.1).2.nodes :=
        fun v' hv' => (hnodes1 _).2 (Or.inl (hnode v' (List.mem_cons_of_mem _ hv')))
      obtain ⟨i1, i2, i3, i4, i5, i6, E2, hE2, hE2L, hk2, hb2⟩ :=
        ih (R.1.1, R.1.2.1) hlow1 hsub1 hnodeL _ rfl
      set G := actFold w (geAct (D := w.D)) geStop L (R.1.1, R.1.2.1) with hG
      have h1 : EGood w E1 s.2 R.1.2.1 :=
        ⟨fun e he => ⟨(hE1 e he).1, (hE1 e he).2.1⟩, hnd1, hrv1, hed1⟩
      have hE1v : ∀ e ∈ E1, e.1 = v := fun e he =>
        (((hE1 e he).2.2.1.dist_eq_zero_iff).1 (by have := (hE1 e he).2.2.2; omega)).symm
      refine ⟨i1, fun x hx => i2 x ((hnodes1 x).2 (Or.inl hx)), ?_, i4, ?_, ?_,
        E1 ++ E2, EGood.append hsub1 h1 hE2, ?_, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact i2 _ ((hnodes1 _).2 (Or.inr ⟨x, hx, rfl⟩))
        · exact i3 x hx
      · intro h0 v' hv'
        rcases List.mem_cons.1 hv' with rfl | hv'
        · have h0' : 0 ≤ R.1.1 := by
            have : (0 : ℤ) ≤ G.1.1 := h0
            rw [hb2] at this
            simp only at this
            omega
          exact ge_freePort_mono hE2.sub (hfp1 le_rfl h0')
        · exact i5 h0 v' hv'
      · intro d hd
        rcases i6 d hd with h | ⟨x, hx, he⟩ | ⟨x, hx, he⟩
        · rcases htg d h with h' | h' | ⟨x, hx, he⟩
          · exact Or.inl h'
          · exact Or.inr (Or.inr ⟨v, List.mem_cons.2 (Or.inl rfl), h'⟩)
          · exact Or.inr (Or.inl ⟨x, List.mem_append_left _ hx, he⟩)
        · exact Or.inr (Or.inl ⟨x, List.mem_append_right _ hx, he⟩)
        · exact Or.inr (Or.inr ⟨x, List.mem_cons_of_mem _ hx, he⟩)
      · intro e he
        rcases List.mem_append.1 he with he | he
        · rw [hE1v e he]; exact List.mem_cons.2 (Or.inl rfl)
        · exact List.mem_cons_of_mem _ (hE2L e he)
      · show R.2.length + G.2.1 = 2 * (E1 ++ E2).length
        rw [hlen1, hk2, List.length_append]; ring
      · show G.1.1 = s.1 - ((E1 ++ E2).length : ℤ)
        rw [hb2, List.length_append]
        simp only
        rw [hb1]; push_cast; ring

/-! ## Counting the new edges -/

/-- The darts explored from the nodes of `B_f` are new edges of `B_{f+1}`, pairwise distinct. -/
theorem ge_count (w : GraphAgentInstance) (M N : Map) (f : ℕ) (hM : Represents w M f)
    (E : List (Fin w.n × Fin w.D)) (hE : EGood w E M N) (hEL : ∀ e ∈ E, BallNode w f e.1) :
    ballEdges w f + E.length ≤ ballEdges w (f + 1) := by
  classical
  have hEn : E.Nodup := List.Nodup.of_map _ hE.2.1
  set S := E.map fun e => s(e.1, w.G.nbr e.1 e.2) with hS
  have hmem : ∀ e ∈ E, s(e.1, w.G.nbr e.1 e.2) ∈ huntMap_edgeBall w (f + 1) ∧
      s(e.1, w.G.nbr e.1 e.2) ∉ huntMap_edgeBall w f := by
    intro e he
    obtain ⟨hp, hnot⟩ := hE.1 e he
    obtain ⟨hr, hd⟩ := trim_ballNode_dist w (hEL e he)
    have hadj := cdfs_adj w hp
    refine ⟨⟨(SimpleGraph.mem_edgeSet _).2 hadj, e.1, Sym2.mem_mk_left _ _, hr, by omega⟩, ?_⟩
    rintro ⟨_, a, ha, _, hda⟩
    rcases Sym2.mem_iff.1 ha with h | h <;> rw [h] at hda
    · exact hnot (hM.dart_mem _ _ ⟨hp, hr, Or.inl hda⟩)
    · exact hnot (hM.dart_mem _ _ ⟨hp, hr, Or.inr hda⟩)
  have hnodupS : S.Nodup := by
    refine List.Nodup.map_on ?_ hEn
    rintro ⟨u, p⟩ he ⟨u', p'⟩ he' hh
    change s(u, w.G.nbr u p) = s(u', w.G.nbr u' p') at hh
    have hp := (hE.1 _ he).1
    have hp' := (hE.1 _ he').1
    rcases Sym2.eq_iff.1 hh with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1
      by_contra hne
      have hpp : p ≠ p' := fun h => hne (by rw [h])
      exact w.G.nbr_inj u p p' hp hp' hpp h2
    · exfalso
      subst h2
      have hrv := w.G.rev_valid u p hp
      have hrs := w.G.rev_spec u p hp
      have hpq : p' = w.G.rev u p := by
        by_contra hne
        exact w.G.nbr_inj _ p' (w.G.rev u p) hp' hrv hne (h1.symm.trans hrs.symm)
      exact hE.2.2.1 _ he _ he' (by simp only; rw [hpq])
  have hdisj : Disjoint (huntMap_edgeBall w f) (↑S.toFinset : Set (Sym2 (Fin w.n))) := by
    refine Set.disjoint_left.2 fun a ha ha' => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 ha'))
    exact (hmem e he).2 ha
  have hsub : huntMap_edgeBall w f ∪ ↑S.toFinset ⊆ huntMap_edgeBall w (f + 1) := by
    rintro a (ha | ha)
    · obtain ⟨h1, b, hb, hr, hd⟩ := ha
      exact ⟨h1, b, hb, hr, by omega⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 ha))
      exact (hmem e he).1
  have h := Set.ncard_le_ncard hsub (huntMap_edgeBallFinite w (f + 1))
  rw [Set.ncard_union_eq hdisj (huntMap_edgeBallFinite w f) (Finset.finite_toSet _),
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodupS, hS, List.length_map] at h
  exact h

/-- The darts explored from the nodes of `B_f` are at most `D · |M.nodes|`. -/
theorem ge_countD (w : GraphAgentInstance) (M N : Map) (f : ℕ) (hM : Represents w M f)
    (E : List (Fin w.n × Fin w.D)) (hE : EGood w E M N) (hEL : ∀ e ∈ E, BallNode w f e.1) :
    E.length ≤ w.D * M.nodes.length := by
  classical
  have hEn : E.Nodup := List.Nodup.of_map _ hE.2.1
  have hnd : (E.map fun e => (w.nodeLabel e.1, e.2.val)).Nodup := by
    refine List.Nodup.map_on ?_ hEn
    rintro ⟨u, p⟩ _ ⟨u', p'⟩ _ hh
    simp only [Prod.mk.injEq] at hh
    rw [w.nodeLabel.injective hh.1, Fin.ext hh.2]
  have hsub : (E.map fun e => (w.nodeLabel e.1, e.2.val)).toFinset ⊆
      (M.nodes.map Prod.fst).toFinset ×ˢ Finset.range w.D := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
    rw [Finset.mem_product, List.mem_toFinset, Finset.mem_range]
    exact ⟨List.mem_map.2 ⟨_, hM.node_mem _ (hEL e he), rfl⟩, e.2.isLt⟩
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_product, List.toFinset_card_of_nodup hnd, List.length_map,
    Finset.card_range] at h1
  have h2 := List.toFinset_card_le (M.nodes.map Prod.fst)
  rw [List.length_map] at h2
  calc E.length ≤ _ := h1
    _ ≤ M.nodes.length * w.D := Nat.mul_le_mul_right _ h2
    _ = _ := Nat.mul_comm _ _

/-- **[Bouchard2023Almost], Lemma 5.3 for `l = 1`** (untrimmed map). -/
theorem exists_geOne :
    ∃ (g : (D : ℕ) → Obs → Option ℕ → Map → Prog D (Bool × Map)) (c : ℕ),
      ∀ (w : GraphAgentInstance) (f : ℕ) (m : Option ℕ) (M : Map),
        Represents w M f → (∀ m0, m = some m0 → 1 ≤ m0) →
        (g w.D (obsAt w (src w)) m M).endAt w (src w) = src w ∧
        MapSub w ((g w.D (obsAt w (src w)) m M).run w (src w)).1.2 ∧
        MapContains w ((g w.D (obsAt w (src w)) m M).run w (src w)).1.2 f ∧
        (m = none →
          ((g w.D (obsAt w (src w)) m M).run w (src w)).1.1 = true ∧
          (M.complete = false → ((g w.D (obsAt w (src w)) m M).run w (src w)).2 ≠ []) ∧
          ((g w.D (obsAt w (src w)) m M).run w (src w)).2.length ≤ c * (ballEdges w (f + 1) + 1)) ∧
        (∀ m0, m = some m0 →
          ((g w.D (obsAt w (src w)) m M).run w (src w)).2.length ≤ c * (ballEdges w f + m0 + 1) ∧
          (((g w.D (obsAt w (src w)) m M).run w (src w)).1.1 = false →
            ballEdges w f + m0 < ballEdges w (f + 1))) ∧
        (((g w.D (obsAt w (src w)) m M).run w (src w)).1.1 = true →
          MapContains w ((g w.D (obsAt w (src w)) m M).run w (src w)).1.2 (f + 1) ∧
          ∀ v, BallNode w (f + 1) v → BallNode w f v ∨ v ∈ ((g w.D (obsAt w (src w)) m M).run w (src w)).2) := by
  classical
  refine ⟨geProg, 2, ?_⟩
  intro w f m M hM _
  have hb0 : (-1 : ℤ) ≤ geBound w.D m M := by
    cases m <;> exact le_trans (by norm_num) (Int.natCast_nonneg _)
  have hact : ∀ (s : ℤ × Map) (v : Fin w.n), BallNode w f v →
      (geAct (D := w.D) s (obsAt w v)).endAt w v = v := fun s v _ => ge_act_end w s v
  obtain ⟨L, _, hLmem, hend, hst1, hlen, hlen2, _, hU⟩ :=
    tour_spec w geAct geStop M f hM hact (geBound w.D m M, M)
  have hrun : (geProg w.D (obsAt w (src w)) m M).run w (src w) =
      ((decide (0 ≤ ((tour (D := w.D) geAct geStop M (obsAt w (src w))
          (geBound w.D m M, M)).run w (src w)).1.1),
        ((tour (D := w.D) geAct geStop M (obsAt w (src w)) (geBound w.D m M, M)).run w
          (src w)).1.2),
        ((tour (D := w.D) geAct geStop M (obsAt w (src w)) (geBound w.D m M, M)).run w
          (src w)).2) := by
    simp only [geProg, Prog.run_bind, Prog.run, List.append_nil]
  have hendP : (geProg w.D (obsAt w (src w)) m M).endAt w (src w) = src w := by
    unfold Prog.endAt at hend ⊢
    rw [hrun]
    exact hend
  obtain ⟨hsub, hnodes, hUn, hlow, hcomp, hedges, E, hE, hEL, hk, hbE⟩ :=
    ge_fold w L (geBound w.D m M, M) hb0 (mapSub_of_represents w M f hM).1
      (fun v hv => hM.node_mem v ((hLmem v).1 hv)) _ rfl
  have hEL' : ∀ e ∈ E, BallNode w f e.1 := fun e he => (hLmem _).1 (hEL e he)
  have hcount := ge_count w M _ f hM E hE hEL'
  refine ⟨hendP, ?_⟩
  rw [hrun, hst1]
  dsimp only
  set F := actFold w (geAct (D := w.D)) geStop L (geBound w.D m M, M) with hF
  set T := tour (D := w.D) geAct geStop M (obsAt w (src w)) (geBound w.D m M, M) with hT
  refine ⟨hsub, ⟨fun v hv => hnodes _ (hM.node_mem v hv),
    fun v p hp => hE.sub _ (hM.dart_mem v p hp)⟩, ?_, ?_, ?_⟩
  · rintro rfl
    have hD := ge_countD w M _ f hM E hE hEL'
    have hb' : 0 ≤ F.1.1 := by
      rw [hbE]
      show (0 : ℤ) ≤ ((w.D * M.nodes.length : ℕ) : ℤ) - (E.length : ℤ)
      generalize w.D * M.nodes.length = K at hD ⊢
      omega
    refine ⟨decide_eq_true hb', ?_, ?_⟩
    · intro hc hnil
      have hk0 : E.length = 0 := by
        have := hlen2
        rw [hnil, List.length_nil] at this
        omega
      have hE0 : E = [] := List.eq_nil_of_length_eq_zero hk0
      subst hE0
      have hcm : M.complete = true := by
        unfold Map.complete
        rw [List.all_eq_true]
        intro x hx
        obtain ⟨v, hv, rfl⟩ := hM.mem_node x hx
        rw [List.all_eq_true]
        intro p hp
        have h1 := ge_hasDart_of_none (hcomp hb' v ((hLmem v).2 hv)) (List.mem_range.1 hp)
        unfold Map.hasDart at h1
        rw [List.any_eq_true] at h1 ⊢
        obtain ⟨e, he, h2⟩ := h1
        refine ⟨e, ?_, h2⟩
        rcases (hE.2.2.2 e).1 he with h | ⟨_, h, _⟩
        · exact h
        · simp at h
      rw [hcm] at hc
      exact Bool.noConfusion hc
    · omega
  · intro m0 hm0
    subst hm0
    have hb' : F.1.1 = (m0 : ℤ) - E.length := hbE
    refine ⟨by omega, ?_⟩
    intro hfalse
    have : F.1.1 < 0 := by simpa using hfalse
    omega
  · intro htrue
    have hb' : 0 ≤ F.1.1 := of_decide_eq_true htrue
    have hcompl : ∀ v, BallNode w f v → ∀ p : Fin w.D, p.val < w.G.degree v →
        dartCode w v p ∈ F.1.2.edges := by
      intro v hv p hp
      have h1 := ge_hasDart_of_none (hcomp hb' v ((hLmem v).2 hv)) hp
      unfold Map.hasDart at h1
      rw [List.any_eq_true] at h1
      obtain ⟨e, he, h2⟩ := h1
      obtain ⟨v', p', _, rfl⟩ := hsub.dart e he
      simp only [Bool.and_eq_true, beq_iff_eq, dartCode] at h2
      have hv' : v' = v := w.nodeLabel.injective h2.1
      subst hv'
      have : p' = p := Fin.ext h2.2
      subst this
      exact he
    have hB : ∀ v, BallNode w (f + 1) v → BallNode w f v ∨ v ∈ F.2.2 := by
      intro v hv
      by_cases hvf : BallNode w f v
      · exact Or.inl hvf
      right
      rcases hv with hv | ⟨p, hp, hr, hd⟩
      · exact absurd (Or.inl hv) hvf
      have hdv : ¬ w.H.dist (src w) v ≤ f := fun h => hvf (ballNode_of_dist_le w hr h)
      have hadj := cdfs_adj w hp
      have hru : w.H.Reachable (src w) (w.G.nbr v p) := hr.trans hadj.reachable
      have hdu : w.H.dist (src w) (w.G.nbr v p) ≤ f := by omega
      have hbu : BallNode w f (w.G.nbr v p) := ballNode_of_dist_le w hru hdu
      have hq := w.G.rev_valid v p hp
      have hback := w.G.rev_spec v p hp
      have hd1 := hcompl _ hbu _ hq
      rcases hedges _ hd1 with h | ⟨x, hx, hxe⟩ | ⟨x, hx, hxe⟩
      · exfalso
        obtain ⟨v'', p'', hin, heq⟩ := hM.mem_dart _ h
        obtain ⟨rfl, rfl⟩ := cdfs_dartCode_inj w heq
        rcases hin with ⟨_, _, hd' | hd'⟩
        · have := (trim_adj w hru (cdfs_adj w hq)).2
          rw [hback] at this
          omega
        · rw [hback] at hd'
          omega
      · have h2 : w.nodeLabel (w.G.nbr (w.G.nbr v p) (w.G.rev v p)) = w.nodeLabel x := hxe
        rw [hback] at h2
        rw [w.nodeLabel.injective h2]
        exact hx
      · exfalso
        have h2 : w.nodeLabel (w.G.nbr (w.G.nbr v p) (w.G.rev v p)) = w.nodeLabel x := hxe
        rw [hback] at h2
        rw [w.nodeLabel.injective h2] at hvf
        exact hvf ((hLmem x).1 hx)
    refine ⟨⟨fun v hv => ?_, fun v p hp => ?_⟩, fun v hv => ?_⟩
    · rcases hB v hv with h | h
      · exact hnodes _ (hM.node_mem v h)
      · exact hUn v h
    · obtain ⟨hp, hr, hd⟩ := hp
      by_cases hdv : w.H.dist (src w) v ≤ f
      · exact hcompl v (ballNode_of_dist_le w hr hdv) p hp
      · have hadj := cdfs_adj w hp
        have hru : w.H.Reachable (src w) (w.G.nbr v p) := hr.trans hadj.reachable
        have hdu : w.H.dist (src w) (w.G.nbr v p) ≤ f := by omega
        have hbu : BallNode w f (w.G.nbr v p) := ballNode_of_dist_le w hru hdu
        have hq := w.G.rev_valid v p hp
        have := hsub.symm _ _ (hcompl _ hbu _ hq)
        rwa [cdfs_revdart w hp] at this
    · rcases hB v hv with h | h
      · exact Or.inl h
      · exact Or.inr (hU v h)

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
