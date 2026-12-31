module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Program

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), exhausted bound: edge count

Piece of hub task 2412 ([Bouchard2023Almost], Lemma 5.3, Claim 5.3, PDF p.19-24): invariants for `geTwo_false`.

| source | Lean | status |
|---|---|---|
| Claim 5.3: the explored edges are new edges of `B_{f+2l-1}` | `geTwo_exh_count` | PROVED |
| the same with `f ≤ K` (the use `K = f + 2l - 1`) | `geTwo_exh_count_of_le` | PROVED |
| the stub without `f ≤ K` fails (`f = 1`, `K = 0`, `E = []`) | `geTwo_exh_count_counterexample` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- **Claim 5.3, counting** (with `f ≤ K`, as in its use `K = f + 2l - 1`): fresh, pairwise distinct
darts of `B_K` over a map of `B_f` are new edges of `B_K`. -/
theorem geTwo_exh_count_of_le (w : GraphAgentInstance) (M N : Map) (f K : ℕ) (hfK : f ≤ K)
    (hM : Represents w M f) (E : List (Fin w.n × Fin w.D)) (hE : EGood w E M N)
    (hK : ∀ e ∈ E, InBall w K e.1 e.2) :
    ballEdges w f + E.length ≤ ballEdges w K := by
  classical
  have hEn : E.Nodup := List.Nodup.of_map _ hE.2.1
  set S := E.map fun e => s(e.1, w.G.nbr e.1 e.2) with hS
  have hmem : ∀ e ∈ E, s(e.1, w.G.nbr e.1 e.2) ∈ huntMap_edgeBall w K ∧
      s(e.1, w.G.nbr e.1 e.2) ∉ huntMap_edgeBall w f := by
    intro e he
    obtain ⟨hp, hnot⟩ := hE.1 e he
    have hin := hK e he
    obtain ⟨_, hr, hd⟩ := id hin
    have hadj := cdfs_adj w hp
    refine ⟨⟨(SimpleGraph.mem_edgeSet _).2 hadj, ?_⟩, ?_⟩
    · rcases hd with hd | hd
      · exact ⟨e.1, Sym2.mem_mk_left _ _, hr, hd⟩
      · exact ⟨w.G.nbr e.1 e.2, Sym2.mem_mk_right _ _, (huntMap_reverseInBall w hin).2.1, hd⟩
    · rintro ⟨_, a, ha, _, hda⟩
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
  have hsub : huntMap_edgeBall w f ∪ ↑S.toFinset ⊆ huntMap_edgeBall w K := by
    rintro a (ha | ha)
    · obtain ⟨h1, b, hb, hr, hd⟩ := ha
      exact ⟨h1, b, hb, hr, by omega⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 (Finset.mem_coe.1 ha))
      exact (hmem e he).1
  have h := Set.ncard_le_ncard hsub (huntMap_edgeBallFinite w K)
  rw [Set.ncard_union_eq hdisj (huntMap_edgeBallFinite w f) (Finset.finite_toSet _),
    Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodupS, hS, List.length_map] at h
  exact h

/-! ## The stated bound fails for `K < f` -/

/-- The map of all darts and nodes reachable from the source. -/
noncomputable def geTwo_fullMap (w : GraphAgentInstance) : Map := by
  classical
  exact ⟨w.nodeLabel (src w),
    ((Finset.univ.filter fun v : Fin w.n => w.H.Reachable (src w) v).toList).map
      fun v => (w.nodeLabel v, w.G.degree v),
    ((Finset.univ.filter fun e : Fin w.n × Fin w.D =>
      e.2.val < w.G.degree e.1 ∧ w.H.Reachable (src w) e.1).toList).map
      fun e => dartCode w e.1 e.2⟩

/-- The full map `geTwo_fullMap w` is a sub-map of the instance `w` (`MapSub`): its source label is the source node's, every listed node is a real node with its degree, and every listed dart code is the code of a valid port of a reachable node, whose reverse dart is also listed. -/
theorem geTwo_fullMap_sub (w : GraphAgentInstance) : MapSub w (geTwo_fullMap w) := by
  classical
  refine ⟨rfl, ?_, ?_, ?_⟩
  · intro x hx
    simp only [geTwo_fullMap, List.mem_map] at hx
    obtain ⟨v, _, rfl⟩ := hx
    exact ⟨v, rfl⟩
  · intro e he
    simp only [geTwo_fullMap, List.mem_map, Finset.mem_toList, Finset.mem_filter] at he
    obtain ⟨⟨v, p⟩, ⟨_, hp, _⟩, rfl⟩ := he
    exact ⟨v, p, hp, rfl⟩
  · intro v p hv
    simp only [geTwo_fullMap, List.mem_map, Finset.mem_toList, Finset.mem_filter] at hv ⊢
    obtain ⟨⟨v', p'⟩, ⟨_, hp, hr⟩, he⟩ := hv
    obtain ⟨rfl, rfl⟩ := cdfs_dartCode_inj w he
    refine ⟨⟨w.G.nbr v' p', w.G.rev v' p'⟩, ⟨Finset.mem_univ _, w.G.rev_valid _ _ hp, ?_⟩, rfl⟩
    exact hr.trans ⟨SimpleGraph.Walk.cons (cdfs_adj w hp) SimpleGraph.Walk.nil⟩

/-- For every radius `k`, the full map contains `B_k` (`MapContains w _ k`): every node of the ball (the source or the end of a dart in the ball) is listed, and every valid dart in the ball is listed. It holds because those nodes and darts are reachable from the source. -/
theorem geTwo_fullMap_contains (w : GraphAgentInstance) (k : ℕ) :
    MapContains w (geTwo_fullMap w) k := by
  classical
  refine ⟨?_, ?_⟩
  · intro v hv
    have hr : w.H.Reachable (src w) v := by
      rcases hv with rfl | ⟨p, hp⟩
      · exact SimpleGraph.Reachable.refl _
      · exact hp.2.1
    simp only [geTwo_fullMap, List.mem_map, Finset.mem_toList, Finset.mem_filter]
    exact ⟨v, ⟨Finset.mem_univ _, hr⟩, rfl⟩
  · intro v p hv
    simp only [geTwo_fullMap, List.mem_map, Finset.mem_toList, Finset.mem_filter]
    exact ⟨⟨v, p⟩, ⟨Finset.mem_univ _, hv.1, hv.2.1⟩, rfl⟩

/-- Every instance has a map representing `B_k`. -/
theorem geTwo_exists_represents (w : GraphAgentInstance) (k : ℕ) : ∃ M, Represents w M k :=
  ⟨_, represents_trim w _ k (geTwo_fullMap_sub w) (geTwo_fullMap_contains w k)⟩

/-- The ball `B_0` has no edges: `ballEdges w 0 = 0`, since the explored-edge set `huntMap_edgeBall w 0` is empty. -/
theorem geTwo_ballEdges_zero (w : GraphAgentInstance) : ballEdges w 0 = 0 := by
  change (huntMap_edgeBall w 0).ncard = 0
  have : huntMap_edgeBall w 0 = ∅ := by
    ext e
    simp [huntMap_edgeBall]
  rw [this, Set.ncard_empty]

/-- The source has a port: `B_1` has an edge. -/
theorem geTwo_ballEdges_one_pos (w : GraphAgentInstance) (hd : 0 < w.G.degree (src w)) :
    1 ≤ ballEdges w 1 := by
  change 1 ≤ (huntMap_edgeBall w 1).ncard
  have hD : 0 < w.D := lt_of_lt_of_le hd (w.G.degree_le _)
  let p : Fin w.D := ⟨0, hD⟩
  have hp : p.val < w.G.degree (src w) := hd
  have hmem : s(src w, w.G.nbr (src w) p) ∈ huntMap_edgeBall w 1 :=
    ⟨(SimpleGraph.mem_edgeSet _).2 (cdfs_adj w hp), src w, Sym2.mem_mk_left _ _,
      SimpleGraph.Reachable.refl _, by simp⟩
  exact Nat.one_le_iff_ne_zero.2
    ((Set.ncard_pos (huntMap_edgeBallFinite w 1)).2 ⟨_, hmem⟩).ne'

/-- **The statement of `geTwo_exh_count` without `f ≤ K` is false**: at `f = 1`, `K = 0`,
`E = []`, it would give `e(1) ≤ e(0) = 0` on every instance whose source has a port. -/
theorem geTwo_exh_count_false (w : GraphAgentInstance) (hd : 0 < w.G.degree (src w)) :
    ¬ ∀ (M N : Map) (f K : ℕ), Represents w M f → ∀ E : List (Fin w.n × Fin w.D),
      EGood w E M N → (∀ e ∈ E, InBall w K e.1 e.2) →
      ballEdges w f + E.length ≤ ballEdges w K := by
  intro h
  obtain ⟨M, hM⟩ := geTwo_exists_represents w 1
  have := h M M 1 0 hM [] (EGood.nil w M) (by simp)
  have h1 := geTwo_ballEdges_one_pos w hd
  rw [geTwo_ballEdges_zero] at this
  simp at this
  omega

/-- One edge `0 — 1`, one port per node. -/
def geTwo_edgeGraph : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin 2) 1 where
  degree := fun _ => 1
  degree_le := fun _ => le_rfl
  nbr := fun v _ => if v = 0 then 1 else 0
  nbr_inj := by decide
  rev := fun _ _ => 0
  rev_valid := by decide
  rev_spec := by decide

/-- The two-node instance with one edge. -/
def geTwo_edgeInst : GraphAgentInstance where
  n := 2
  D := 1
  G := geTwo_edgeGraph
  H := ⊤
  hAdj := inferInstance
  compat := by decide
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 1

/-- **Counterexample to `geTwo_exh_count` as stated**, on the two-node instance. -/
theorem geTwo_exh_count_counterexample :
    ∃ (w : GraphAgentInstance) (M N : Map) (f K : ℕ) (_ : Represents w M f)
      (E : List (Fin w.n × Fin w.D)) (_ : EGood w E M N) (_ : ∀ e ∈ E, InBall w K e.1 e.2),
      ¬ ballEdges w f + E.length ≤ ballEdges w K := by
  by_contra hcon
  exact geTwo_exh_count_false geTwo_edgeInst (by decide) fun M N f K hM E hE hK =>
    Classical.byContradiction fun hn => hcon ⟨_, M, N, f, K, hM, E, hE, hK, hn⟩

/-- Fresh, pairwise distinct darts of `B_K` over a map of `B_f` are new edges of `B_K`. -/
theorem geTwo_exh_count (w : GraphAgentInstance) (M N : Map) (f K : ℕ) (hfK : f ≤ K)
    (hM : Represents w M f) (E : List (Fin w.n × Fin w.D)) (hE : EGood w E M N)
    (hK : ∀ e ∈ E, InBall w K e.1 e.2) :
    ballEdges w f + E.length ≤ ballEdges w K := by
  exact geTwo_exh_count_of_le w M N f K hfK hM E hE hK

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
