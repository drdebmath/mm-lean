module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Cdfs
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.RootedTree

@[expose] public section

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- `CdfsRawWalks T root depth`: the root label lies in the node list of the raw tree `T`, and every node of `T` is reached from it by a walk of length at most `depth` in the dart graph of `T`. -/
def CdfsRawWalks (T : Tr) (root depth : ℕ) : Prop :=
  ∃ hr : root ∈ T.1.toFinset,
    ∀ v : T.1.toFinset, ∃ p : (exploreDartGraph T.1.toFinset T.2).Walk ⟨root, hr⟩ v,
      p.length ≤ depth

/-- The one-node raw tree `([root], [])` satisfies `CdfsRawWalks` for any root and depth, via the empty walk. -/
private theorem cdfs_raw_singleton (root depth : ℕ) :
    CdfsRawWalks ([root], []) root depth := by
  refine ⟨by simp, fun v => ?_⟩
  have hv : v.val = root := by simpa using v.property
  have he : v = ⟨root, by simp⟩ := Subtype.ext hv
  subst v
  exact ⟨.nil, Nat.zero_le _⟩

/-- Joining a raw tree `A` (root `root`, depth `depth + 1`) and a raw tree `B` (root `child`, depth `depth`) with distinct roots by the dart `(root, port, child, rev)` yields a raw tree rooted at `root` with `CdfsRawWalks` at depth `depth + 1`. -/
private theorem cdfs_raw_merge (A B : Tr) (root child port rev depth : ℕ)
    (ha : CdfsRawWalks A root (depth + 1)) (hb : CdfsRawWalks B child depth)
    (hne : root ≠ child) :
    CdfsRawWalks (A.1 ++ B.1 ++ [root, child], A.2 ++ B.2 ++ [(root, port, child, rev)])
      root (depth + 1) := by
  obtain ⟨ha, wa⟩ := ha
  obtain ⟨hb, wb⟩ := hb
  let V := (A.1 ++ B.1 ++ [root, child]).toFinset
  let E := A.2 ++ B.2 ++ [(root, port, child, rev)]
  let G := exploreDartGraph V E
  have hla : A.1.toFinset ⊆ V := fun x hx => by
    simp only [V, List.mem_toFinset, List.mem_append]
    exact Or.inl (Or.inl (List.mem_toFinset.mp hx))
  have hlb : B.1.toFinset ⊆ V := fun x hx => by
    simp only [V, List.mem_toFinset, List.mem_append]
    exact Or.inl (Or.inr (List.mem_toFinset.mp hx))
  let fa : exploreDartGraph A.1.toFinset A.2 →g G :=
    ⟨fun v => ⟨v.val, hla v.property⟩, by
      rintro a b ⟨hn, e, he, hends⟩
      exact ⟨fun heq => hn (Subtype.ext (congrArg (fun x : V => x.val) heq)), e,
        List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl he))), hends⟩⟩
  let fb : exploreDartGraph B.1.toFinset B.2 →g G :=
    ⟨fun v => ⟨v.val, hlb v.property⟩, by
      rintro a b ⟨hn, e, he, hends⟩
      exact ⟨fun heq => hn (Subtype.ext (congrArg (fun x : V => x.val) heq)), e,
        List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr he))), hends⟩⟩
  have hbridge : G.Adj (fa ⟨root, ha⟩) (fb ⟨child, hb⟩) :=
    ⟨fun heq => hne (congrArg Subtype.val heq), (root, port, child, rev),
      List.mem_append.mpr (Or.inr (by simp)), Or.inl ⟨rfl, rfl⟩⟩
  refine ⟨hla ha, ?_⟩
  intro v
  have hv := v.property
  simp only [List.mem_toFinset, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
  have hfromA (h : v.val ∈ A.1) : ∃ p : G.Walk ⟨root, hla ha⟩ v, p.length ≤ depth + 1 := by
    let a : A.1.toFinset := ⟨v.val, List.mem_toFinset.mpr h⟩
    obtain ⟨p, hp⟩ := wa a
    have he : fa a = v := Subtype.ext rfl
    have hm : ∃ q : G.Walk (fa ⟨root, ha⟩) (fa a), q.length ≤ depth + 1 :=
      ⟨p.map fa, by simpa using hp⟩
    rwa [he] at hm
  have hfromB (h : v.val ∈ B.1) : ∃ p : G.Walk ⟨root, hla ha⟩ v, p.length ≤ depth + 1 := by
    let b : B.1.toFinset := ⟨v.val, List.mem_toFinset.mpr h⟩
    obtain ⟨p, hp⟩ := wb b
    have he : fb b = v := Subtype.ext rfl
    have hm : ∃ q : G.Walk (fa ⟨root, ha⟩) (fb b), q.length ≤ depth + 1 :=
      ⟨.cons hbridge (p.map fb), by simpa using Nat.succ_le_succ hp⟩
    rwa [he] at hm
  rcases hv with (h | h) | (h | h)
  · exact hfromA h
  · exact hfromB h
  · exact hfromA (h.symm ▸ List.mem_toFinset.mp ha)
  · exact hfromB (h.symm ▸ List.mem_toFinset.mp hb)

/-- For any CDFS run of depth `depth` from `u` with a nonnegative-bounded budget (`-1 ≤ b`), a map `M` consistent with `w` and containing `u`, the returned raw tree satisfies `CdfsRawWalks` rooted at the label of `u`, for any marked list. Proved by induction on depth, using `cdfs_raw_merge` at each new child. -/
private theorem cdfs_raw_walks (w : GraphAgentInstance) (depth : ℕ) :
    ∀ (marked : List ℕ) (u : Fin w.n) (M : Map) (b : ℤ),
      -1 ≤ b → MapSub w M → (w.nodeLabel u, w.G.degree u) ∈ M.nodes →
      CdfsRawWalks ((cdfs (D := w.D) depth marked (obsAt w u) M b).run w u).1.2.2
        (w.nodeLabel u) depth := by
  induction depth with
  | zero =>
    intro marked u M b _ _ _
    exact cdfs_raw_singleton _ 0
  | succ d ih =>
    intro marked u M b hb hM hu
    let marks := w.nodeLabel u :: marked
    let child : Obs → List ℕ → Map → ℤ → Prog w.D (ℤ × Map × Tr) :=
      fun o mk N budget => cdfs d mk o N budget
    have loop (k : ℕ) (N : Map) (budget : ℤ) (T : Tr)
        (hb' : -1 ≤ budget) (hN : MapSub w N)
        (hu' : (w.nodeLabel u, w.G.degree u) ∈ N.nodes)
        (hT : CdfsRawWalks T (w.nodeLabel u) (d + 1)) :
        CdfsRawWalks ((cdfsLoop child marks (obsAt w u) k N budget T).run w u).1.2.2
          (w.nodeLabel u) (d + 1) := by
      induction k generalizing N budget T with
      | zero => exact hT
      | succ k step =>
        by_cases hneg : budget < 0
        · simpa only [cdfsLoop, hneg, ite_true, Prog.run] using hT
        have hfpdef : N.freePort (obsAt w u).1 (obsAt w u).2.1 =
            N.freePort (w.nodeLabel u) (w.G.degree u) := rfl
        rcases hfp : N.freePort (w.nodeLabel u) (w.G.degree u) with _ | p
        · simpa only [cdfsLoop, hneg, ite_false, hfpdef, hfp, Prog.run] using hT
        have hpd := (cdfs_freePort_some hfp).1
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
        by_cases hm : (obsAt w (w.G.nbr u ⟨p, hp⟩)).1 ∈ marks
        · simp only [hm, ite_true, Prog.run, hback]
          exact step N1 (budget - 1) T (by omega) hN1 hu1 hT
        · simp only [hm, ite_false]
          let P := child (obsAt w v) marks N1 (budget - 1)
          let C := (P.run w v).1
          have hc := (cdfs_gen w d marks v N1 (budget - 1) (by omega) hN1 hv1).1
          have hend : P.endAt w v = v := hc.ends
          rw [Prog.run_bind, hend]
          have hvback : w.G.nbr v (w.G.rev u ⟨p, hp⟩) = u := hback
          simp only [Prog.run, hvback]
          have hmerge := cdfs_raw_merge T C.2.2 (w.nodeLabel u) (w.nodeLabel v) p
            ((obsAt w u).2.2.getD p 0) d hT
            (ih marks v N1 (budget - 1) (by omega) hN1 hv1)
            (fun he => (cdfs_adj w (p := ⟨p, hp⟩) hpd).ne (w.nodeLabel.injective he))
          exact step C.2.1 C.1 _ hc.low hc.sub ((hc.nodes _).2 (Or.inl hu1)) hmerge
    exact loop (w.G.degree u) M b ([w.nodeLabel u], []) hb hM hu (cdfs_raw_singleton _ _)

/-- Ignoring repeated darts in a CDFS return preserves connectivity and the
root-depth bound, even when the raw returned graph contains cycles. -/
theorem cdfs_raw_geometry (w : GraphAgentInstance) (depth : ℕ)
    (u : Fin w.n) (M : Map) (b : ℤ) (hb : -1 ≤ b) (hM : MapSub w M)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) :
    let R := ((cdfs (D := w.D) depth [] (obsAt w u) M b).run w u).1
    let labels := R.2.2.1.toFinset
    let G := exploreDartGraph labels R.2.2.2
    G.Connected ∧ ∀ r : labels, r.val = w.nodeLabel u →
      ∀ v : labels, G.dist r v ≤ depth := by
  intro R labels G
  obtain ⟨hr, hwalk⟩ := cdfs_raw_walks w depth [] u M b hb hM hu
  let root : labels := ⟨w.nodeLabel u, hr⟩
  refine ⟨(SimpleGraph.connected_iff_exists_forall_reachable G).mpr
    ⟨root, fun v => let ⟨p, _⟩ := hwalk v; p.reachable⟩, ?_⟩
  intro r he v
  have hr' : r = root := Subtype.ext he
  subst r
  obtain ⟨p, hp⟩ := hwalk v
  exact (G.dist_le p).trans hp

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
