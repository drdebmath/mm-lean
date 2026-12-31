module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Cdfs

@[expose] public section

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- Raw-dart invariant for a traversal `T`, relative to the map `initial` at the start and the map `current` now: every recorded dart `e` in `T.2` is absent from `initial.edges`, present in `current.edges`, and both its source and its target node label lie in the visited list `T.1`. -/
def CdfsRawDarts (T : Tr) (initial current : Map) : Prop :=
  ∀ e ∈ T.2, e ∉ initial.edges ∧ e ∈ current.edges ∧
    e.1 ∈ T.1 ∧ e.2.2.1 ∈ T.1

/-- Transport of `CdfsRawDarts` along map inclusions: if the invariant holds for `I`, `M`, every edge of the new initial map `I'` is in `I`, and every edge of `M` is in `M'`, then it holds for `I'`, `M'` with the same traversal `T`. -/
private theorem CdfsRawDarts.transport {T : Tr} {I M I' M' : Map}
    (h : CdfsRawDarts T I M)
    (hinitial : ∀ e ∈ I'.edges, e ∈ I.edges)
    (hcurrent : ∀ e ∈ M.edges, e ∈ M'.edges) :
    CdfsRawDarts T I' M' := by
  intro e he
  obtain ⟨hnew, hgood, hfrom, hto⟩ := h e he
  exact ⟨fun hm => hnew (hinitial e hm), hcurrent e hgood, hfrom, hto⟩

/-- For a graph agent instance `w`, a start node `u` whose label and degree are in a map `M` that is a sub-map of `w` (`MapSub`), and a budget `b ≥ -1`, the traversal returned by running `cdfs` to any depth from marks `marked` satisfies `CdfsRawDarts` relative to the initial map `M` and the final map. Proved by induction on depth and on the port loop. -/
private theorem cdfs_raw_fresh (w : GraphAgentInstance) (depth : ℕ) :
    ∀ (marked : List ℕ) (u : Fin w.n) (M : Map) (b : ℤ),
      -1 ≤ b → MapSub w M → (w.nodeLabel u, w.G.degree u) ∈ M.nodes →
      let R := ((cdfs (D := w.D) depth marked (obsAt w u) M b).run w u).1
      CdfsRawDarts R.2.2 M R.2.1 := by
  induction depth with
  | zero =>
    intro marked u M b _ _ _ R e he
    cases he
  | succ d ih =>
    intro marked u M b hb hM hu
    let marks := w.nodeLabel u :: marked
    let child : Obs → List ℕ → Map → ℤ → Prog w.D (ℤ × Map × Tr) :=
      fun o mk N budget => cdfs d mk o N budget
    have loop (k : ℕ) (N : Map) (budget : ℤ) (T : Tr)
        (hb' : -1 ≤ budget) (hN : MapSub w N)
        (hu' : (w.nodeLabel u, w.G.degree u) ∈ N.nodes)
        (hbase : ∀ e ∈ M.edges, e ∈ N.edges)
        (hT : CdfsRawDarts T M N) :
        let R := ((cdfsLoop child marks (obsAt w u) k N budget T).run w u).1
        CdfsRawDarts R.2.2 M R.2.1 := by
      induction k generalizing N budget T with
      | zero => exact hT
      | succ k step =>
        by_cases hneg : budget < 0
        · simpa only [cdfsLoop, hneg, ite_true, Prog.run] using hT
        have hfpdef : N.freePort (obsAt w u).1 (obsAt w u).2.1 =
            N.freePort (w.nodeLabel u) (w.G.degree u) := rfl
        rcases hfp : N.freePort (w.nodeLabel u) (w.G.degree u) with _ | p
        · simpa only [cdfsLoop, hneg, ite_false, hfpdef, hfp, Prog.run] using hT
        obtain ⟨hpd, hpfree⟩ := cdfs_freePort_some hfp
        have hp : p < w.D := hpd.trans_le (w.G.degree_le u)
        have hq : (obsAt w u).2.2.getD p 0 < w.D := by
          rw [cdfs_obs_getD w u p hp]
          exact (w.G.rev u ⟨p, hp⟩).isLt
        have hqf : (⟨(obsAt w u).2.2.getD p 0, hq⟩ : Fin w.D) = w.G.rev u ⟨p, hp⟩ :=
          Fin.ext (cdfs_obs_getD w u p hp)
        simp only [cdfsLoop, hneg, ite_false, hfpdef, hfp, hp, dite_true, Prog.run, hq, hqf]
        let v := w.G.nbr u ⟨p, hp⟩
        let N1 := N.addEdge (obsAt w u) p (obsAt w v)
        have hN1 := cdfs_addEdge_sub w N hN u p hp hpd
        have hnodes := cdfs_addEdge_nodes w N hN u p hp
        have hu1 := (hnodes _).2 (Or.inl hu')
        have hv1 := (hnodes (w.nodeLabel v, w.G.degree v)).2 (Or.inr rfl)
        have hback := w.G.rev_spec u ⟨p, hp⟩ hpd
        have hins := EGood.single w N u p hp hpd hpfree
        have hbase1 : ∀ e ∈ M.edges, e ∈ N1.edges := fun e he => hins.sub e (hbase e he)
        by_cases hm : (obsAt w (w.G.nbr u ⟨p, hp⟩)).1 ∈ marks
        · simp only [hm, ite_true, Prog.run, hback]
          exact step N1 (budget - 1) T (by omega) hN1 hu1 hbase1 (hT.transport (fun _ h => h) hins.sub)
        · simp only [hm, ite_false]
          let P := child (obsAt w v) marks N1 (budget - 1)
          let C := (P.run w v).1
          have hc := (cdfs_gen w d marks v N1 (budget - 1) (by omega) hN1 hv1).1
          have hend : P.endAt w v = v := hc.ends
          rw [Prog.run_bind, hend]
          have hvback : w.G.nbr v (w.G.rev u ⟨p, hp⟩) = u := hback
          simp only [Prog.run, hvback]
          let dart : ℕ × ℕ × ℕ × ℕ := (w.nodeLabel u, p, w.nodeLabel v, (obsAt w u).2.2.getD p 0)
          let T' : Tr := (T.1 ++ C.2.2.1 ++ [w.nodeLabel u, w.nodeLabel v],
            T.2 ++ C.2.2.2 ++ [dart])
          have hraw := ih marks v N1 (budget - 1) (by omega) hN1 hv1
          obtain ⟨E, hE, _⟩ := hc.expl
          have hbaseC : ∀ e ∈ M.edges, e ∈ C.2.1.edges := fun e he => hE.sub e (hbase1 e he)
          have oldDarts := hT.transport (I' := M) (fun _ h => h)
            (fun e he => hE.sub e (hins.sub e he))
          have childDarts : CdfsRawDarts C.2.2 M C.2.1 :=
            CdfsRawDarts.transport hraw hbase1 (fun _ h => h)
          have hT' : CdfsRawDarts T' M C.2.1 := by
            intro e he
            simp only [T', List.mem_append, List.mem_singleton] at he
            rcases he with (he | he) | he
            · obtain ⟨hn, hg, ha, hz⟩ := oldDarts e he
              exact ⟨hn, hg, by simp [T', ha], by simp [T', hz]⟩
            · obtain ⟨hn, hg, ha, hz⟩ := childDarts e he
              exact ⟨hn, hg, by simp [T', ha], by simp [T', hz]⟩
            · subst e
              have hcode : dart = dartCode w u ⟨p, hp⟩ := by
                dsimp only [dart, dartCode, v]
                rw [cdfs_obs_getD w u p hp]
              have hnew := (hins.1 (u, ⟨p, hp⟩) (by simp)).2
              have heN1 : dart ∈ N1.edges := by
                rw [hcode]
                exact (hins.2.2.2 _).2 (Or.inr ⟨(u, ⟨p, hp⟩), by simp, Or.inl rfl⟩)
              exact ⟨fun he => hnew (hcode ▸ hbase _ he), hE.sub _ heN1,
                by simp [T', dart], by simp [T', dart]⟩
          exact step C.2.1 C.1 T' hc.low hc.sub ((hc.nodes _).2 (Or.inl hu1)) hbaseC hT'
    exact loop (w.G.degree u) M b ([w.nodeLabel u], []) hb hM hu (fun _ h => h) (by simp [CdfsRawDarts])

/-- Every raw output dart is a recorded new edge. This is the part of
Claim 5.5 that survives discarding darts during normalization. -/
theorem cdfs_raw_dart_new (w : GraphAgentInstance) (depth : ℕ)
    (u : Fin w.n) (M : Map) (b : ℤ) (hb : -1 ≤ b) (hM : MapSub w M)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) :
    let R := ((cdfs (D := w.D) depth [] (obsAt w u) M b).run w u).1
    ∀ e ∈ R.2.2.2, e ∉ M.edges ∧ e ∈ R.2.1.edges ∧
      e.1 ∈ R.2.2.1 ∧ e.2.2.1 ∈ R.2.2.1 := by
  exact cdfs_raw_fresh w depth [] u M b hb hM hu

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
