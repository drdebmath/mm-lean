module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructInv

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l ≥ 2) structure, CDFS keeps node entries of darts

Piece of hub task 2410 ([Bouchard2023Almost], Lemma 5.3, PDF p.19-24): invariants for `geTwo_structure`.

| source | Lean | status |
|---|---|---|
| CDFS records the node entry of the source of every dart | `geTwo_cdfs_nodeClosed` (helpers `geTwo_addEdge_nodeClosed`, `geTwo_cdfsLoop_nodeClosed`, `geTwo_cdfs_nodeClosed_gen`) | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- Recording an edge from `u` keeps `NodeClosed` when `u` already has its entry. -/
theorem geTwo_addEdge_nodeClosed (w : GraphAgentInstance) (M : Map) (hM : MapSub w M)
    (hc : NodeClosed w M) (u : Fin w.n) (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes)
    (p : ℕ) (hp : p < w.D) (hpd : p < w.G.degree u) :
    NodeClosed w (M.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))) := by
  have hn := cdfs_addEdge_nodes w M hM u p hp
  intro v q hv
  rw [cdfs_addEdge_edges w M u p hp hpd] at hv
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with hv | hv | hv
  · exact (hn _).2 (Or.inl (hc v q hv))
  · obtain ⟨rfl, rfl⟩ := cdfs_dartCode_inj w hv
    exact (hn _).2 (Or.inl hu)
  · obtain ⟨rfl, rfl⟩ := cdfs_dartCode_inj w hv
    exact (hn _).2 (Or.inr rfl)

/-- The CDFS loop keeps `NodeClosed` (generalised over the marked labels and the child call). -/
theorem geTwo_cdfsLoop_nodeClosed (w : GraphAgentInstance) {l : ℕ}
    (child : Obs → List ℕ → Map → ℤ → Prog w.D (ℤ × Map × Tr))
    (hchild : ∀ (v : Fin w.n) (mk : List ℕ) (M' : Map) (b' : ℤ), -1 ≤ b' → MapSub w M' →
      (w.nodeLabel v, w.G.degree v) ∈ M'.nodes → NodeClosed w M' →
      RunSpec w v l M' b' ((child (obsAt w v) mk M' b').run w v) ∧
      NodeClosed w ((child (obsAt w v) mk M' b').run w v).1.2.1)
    (marked : List ℕ) (u : Fin w.n) :
    ∀ (k : ℕ) (M : Map) (b : ℤ) (T : Tr), -1 ≤ b → MapSub w M →
      (w.nodeLabel u, w.G.degree u) ∈ M.nodes → NodeClosed w M →
      NodeClosed w ((cdfsLoop child marked (obsAt w u) k M b T).run w u).1.2.1 := by
  intro k
  induction k with
  | zero =>
    intro M b T _ _ _ hc
    exact hc
  | succ k ih =>
    intro M b T hb hM hu hc
    by_cases hneg : b < 0
    · simp only [cdfsLoop, hneg, ite_true, Prog.run]
      exact hc
    have hfpdef : M.freePort (obsAt w u).1 (obsAt w u).2.1 =
        M.freePort (w.nodeLabel u) (w.G.degree u) := rfl
    rcases hfp : M.freePort (w.nodeLabel u) (w.G.degree u) with _ | p
    · simp only [cdfsLoop, hneg, ite_false, hfpdef, hfp, Prog.run]
      exact hc
    obtain ⟨hpd, hpfree⟩ := cdfs_freePort_some hfp
    have hp : p < w.D := lt_of_lt_of_le hpd (w.G.degree_le u)
    have hq : (obsAt w u).2.2.getD p 0 < w.D := by
      rw [cdfs_obs_getD w u p hp]; exact (w.G.rev u ⟨p, hp⟩).isLt
    have hqf : (⟨(obsAt w u).2.2.getD p 0, hq⟩ : Fin w.D) = w.G.rev u ⟨p, hp⟩ :=
      Fin.ext (cdfs_obs_getD w u p hp)
    simp only [cdfsLoop, hneg, ite_false, hfpdef, hfp, hp, dite_true, Prog.run, hq, hqf]
    have hM' := cdfs_addEdge_sub w M hM u p hp hpd
    have hnodes' := cdfs_addEdge_nodes w M hM u p hp
    have hu' := (hnodes' _).2 (Or.inl hu)
    have hv' := (hnodes' (w.nodeLabel (w.G.nbr u ⟨p, hp⟩), w.G.degree (w.G.nbr u ⟨p, hp⟩))).2
      (Or.inr rfl)
    have hc' := geTwo_addEdge_nodeClosed w M hM hc u hu p hp hpd
    have hback := w.G.rev_spec u ⟨p, hp⟩ hpd
    by_cases hm : (obsAt w (w.G.nbr u ⟨p, hp⟩)).1 ∈ marked
    · simp only [hm, ite_true, Prog.run, hback]
      exact ih _ (b - 1) T (by omega) hM' hu' hc'
    · simp only [hm, ite_false]
      obtain ⟨hr, hcc⟩ := hchild (w.G.nbr u ⟨p, hp⟩) marked _ (b - 1) (by omega) hM' hv' hc'
      have hend : Prog.endAt w (child (obsAt w (w.G.nbr u ⟨p, hp⟩)) marked
          (M.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))) (b - 1))
          (w.G.nbr u ⟨p, hp⟩) = w.G.nbr u ⟨p, hp⟩ := hr.ends
      rw [Prog.run_bind, hend]
      simp only [Prog.run, hback]
      have hu2 := (hr.nodes _).2 (Or.inl hu')
      exact ih _ _ _ hr.low hr.sub hu2 hcc

/-- `CDFS` keeps `NodeClosed`, for any marked labels. -/
theorem geTwo_cdfs_nodeClosed_gen (w : GraphAgentInstance) :
    ∀ (l : ℕ) (marked : List ℕ) (u : Fin w.n) (M : Map) (b : ℤ), -1 ≤ b → MapSub w M →
      (w.nodeLabel u, w.G.degree u) ∈ M.nodes → NodeClosed w M →
      NodeClosed w ((cdfs (D := w.D) l marked (obsAt w u) M b).run w u).1.2.1 := by
  intro l
  induction l with
  | zero =>
    intro marked u M b _ _ _ hc
    exact hc
  | succ l ih =>
    intro marked u M b hb hM hu hc
    exact geTwo_cdfsLoop_nodeClosed w (l := l) (fun o' mk M' b' => cdfs l mk o' M' b')
      (fun v mk M' b' hb' hM' hv hc' => ⟨(cdfs_gen w l mk v M' b' hb' hM' hv).1,
        ih mk v M' b' hb' hM' hv hc'⟩) ((obsAt w u).1 :: marked) u
      (w.G.degree u) M b ([(obsAt w u).1], []) hb hM hu hc

/-- CDFS keeps the source entry of every recorded dart. -/
theorem geTwo_cdfs_nodeClosed (w : GraphAgentInstance) (depth : ℕ) (u : Fin w.n) (M : Map)
    (b : ℤ) (hb : -1 ≤ b) (hM : MapSub w M) (hc : NodeClosed w M)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) :
    NodeClosed w ((cdfs (D := w.D) depth [] (obsAt w u) M b).run w u).1.2.1 :=
  geTwo_cdfs_nodeClosed_gen w depth [] u M b hb hM hu hc

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
