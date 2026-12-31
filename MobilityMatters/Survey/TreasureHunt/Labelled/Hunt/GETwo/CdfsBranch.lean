module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GEOne
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.RootedTree

@[expose] public section

/-!
# CDFS branch length and the Explore charge

An incomplete vertex in the CDFS output after a nonnegative-budget run witnesses
a full-length active recursion branch. Its distinct unmarked labels survive
spanning-tree normalization even when their graph distances decrease.
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- A length bound witnessed by distinct discovered labels outside the incoming marks. -/
def CdfsBranch (labels marked : List ℕ) (bound : ℕ) : Prop :=
  ∃ path : List ℕ, path.Nodup ∧ bound ≤ path.length ∧
    ∀ a ∈ path, a ∈ labels ∧ a ∉ marked

/-- `CdfsBranch` is monotone in the label list: if `labels` witnesses a branch of length at least `bound` outside `marked`, and every label of `labels` also lies in a larger list, then that larger list witnesses the same branch (the same path serves). -/
theorem CdfsBranch.mono {labels labels' marked : List ℕ} {bound : ℕ}
    (h : CdfsBranch labels marked bound) (hsub : ∀ a ∈ labels, a ∈ labels') :
    CdfsBranch labels' marked bound := by
  obtain ⟨path, hn, hl, hm⟩ := h
  exact ⟨path, hn, hl, fun a ha => ⟨hsub a (hm a ha).1, (hm a ha).2⟩⟩

/-- Extending a branch by one root. If `labels` has a branch of length at least `bound` outside `root :: marked`, the new list contains `root`, `root` is not in `marked`, and `labels` is contained in the new list, then the new list has a branch of length at least `bound + 1` outside `marked`, obtained by putting `root` in front of the path. -/
theorem CdfsBranch.prepend {labels labels' marked : List ℕ} {root bound : ℕ}
    (h : CdfsBranch labels (root :: marked) bound)
    (hroot : root ∈ labels') (hunmarked : root ∉ marked)
    (hsub : ∀ a ∈ labels, a ∈ labels') :
    CdfsBranch labels' marked (bound + 1) := by
  obtain ⟨path, hn, hl, hm⟩ := h
  refine ⟨root :: path, List.nodup_cons.mpr ⟨?_, hn⟩, by simp only [List.length_cons]; omega, ?_⟩
  · exact fun ha => (hm root ha).2 (List.mem_cons_self ..)
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨hroot, hunmarked⟩
    · exact ⟨hsub a (hm a ha).1, fun h => (hm a ha).2 (List.mem_cons_of_mem _ h)⟩

/-- In a nonnegative-budget run, an incomplete discovered label requires a
recursion branch with at least `depth + 1` distinct discovered vertices. -/
theorem cdfs_incomplete_branch (w : GraphAgentInstance) (depth : ℕ) :
    ∀ (marked : List ℕ) (u : Fin w.n) (M : Map) (b : ℤ),
      -1 ≤ b → MapSub w M → (w.nodeLabel u, w.G.degree u) ∈ M.nodes →
      w.nodeLabel u ∉ marked →
      let R := ((cdfs (D := w.D) depth marked (obsAt w u) M b).run w u).1
      w.nodeLabel u ∈ R.2.2.1 ∧
      (0 ≤ R.1 → ∀ x : Fin w.n, w.nodeLabel x ∈ R.2.2.1 →
        R.2.1.freePort (w.nodeLabel x) (w.G.degree x) ≠ none →
        CdfsBranch R.2.2.1 marked (depth + 1)) := by
  induction depth with
  | zero =>
    intro marked u M b _ _ _ hmark
    refine ⟨by simp [cdfs, Prog.run, obsAt], ?_⟩
    intro _ _ _ _
    refine ⟨[w.nodeLabel u], by simp, by simp, ?_⟩
    intro a ha
    have he : a = w.nodeLabel u := by simpa using ha
    subst a
    exact ⟨by simp [cdfs, Prog.run, obsAt], hmark⟩
  | succ d ih =>
    intro marked u M b hb hM hu hmark
    let marks := w.nodeLabel u :: marked
    let child : Obs → List ℕ → Map → ℤ → Prog w.D (ℤ × Map × Tr) :=
      fun o mk N budget => cdfs d mk o N budget
    have hchild (v : Fin w.n) (mk : List ℕ) (N : Map) (budget : ℤ)
        (hb' : -1 ≤ budget) (hN : MapSub w N)
        (hv : (w.nodeLabel v, w.G.degree v) ∈ N.nodes) :
        RunSpec w v d N budget ((child (obsAt w v) mk N budget).run w v) :=
      (cdfs_gen w d mk v N budget hb' hN hv).1
    have loop (k : ℕ) (N : Map) (budget : ℤ) (T : Tr)
        (hb' : -1 ≤ budget) (hN : MapSub w N)
        (hu' : (w.nodeLabel u, w.G.degree u) ∈ N.nodes)
        (hroot : w.nodeLabel u ∈ T.1)
        (hacc : ∀ x : Fin w.n, x ≠ u → w.nodeLabel x ∈ T.1 →
          N.freePort (w.nodeLabel x) (w.G.degree x) ≠ none →
          CdfsBranch T.1 marked (d + 2)) :
        let R := ((cdfsLoop child marks (obsAt w u) k N budget T).run w u).1
        w.nodeLabel u ∈ R.2.2.1 ∧
        (0 ≤ R.1 → ∀ x : Fin w.n, x ≠ u → w.nodeLabel x ∈ R.2.2.1 →
          R.2.1.freePort (w.nodeLabel x) (w.G.degree x) ≠ none →
          CdfsBranch R.2.2.1 marked (d + 2)) := by
      induction k generalizing N budget T with
      | zero => exact ⟨hroot, fun _ => hacc⟩
      | succ k step =>
        by_cases hneg : budget < 0
        · simp only [cdfsLoop, hneg, ite_true, Prog.run]
          exact ⟨hroot, fun _ => hacc⟩
        have hfpdef : N.freePort (obsAt w u).1 (obsAt w u).2.1 =
            N.freePort (w.nodeLabel u) (w.G.degree u) := rfl
        rcases hfp : N.freePort (w.nodeLabel u) (w.G.degree u) with _ | p
        · simp only [cdfsLoop, hneg, ite_false, hfpdef, hfp, Prog.run]
          exact ⟨hroot, fun _ => hacc⟩
        obtain ⟨hpd, hpfree⟩ := cdfs_freePort_some hfp
        have hp : p < w.D := lt_of_lt_of_le hpd (w.G.degree_le u)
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
        have hsub1 := (EGood.single w N u p hp hpd hpfree).sub
        by_cases hm : (obsAt w (w.G.nbr u ⟨p, hp⟩)).1 ∈ marks
        · simp only [hm, ite_true, Prog.run, hback]
          exact step N1 (budget - 1) T (by omega) hN1 hu1 hroot
            (fun x hxu hx hfree => hacc x hxu hx (fun h => hfree (ge_freePort_mono hsub1 h)))
        · simp only [hm, ite_false]
          let P := child (obsAt w v) marks N1 (budget - 1)
          let C := (P.run w v).1
          have hc := hchild v marks N1 (budget - 1) (by omega) hN1 hv1
          have hend : P.endAt w v = v := hc.ends
          rw [Prog.run_bind, hend]
          have hvback : w.G.nbr v (w.G.rev u ⟨p, hp⟩) = u := hback
          simp only [Prog.run, hvback]
          let T' : Tr := (T.1 ++ C.2.2.1 ++ [w.nodeLabel u, w.nodeLabel v],
            T.2 ++ C.2.2.2 ++ [(w.nodeLabel u, p, w.nodeLabel v, (obsAt w u).2.2.getD p 0)])
          have hu2 := (hc.nodes _).2 (Or.inl hu1)
          have hTroot : w.nodeLabel u ∈ T'.1 := by simp [T', hroot]
          have hstep := step C.2.1 C.1 T' hc.low hc.sub hu2 hTroot
          -- A negative budget stays negative, so only a nonnegative child result
          -- needs a witness for each incomplete label.
          by_cases hC : 0 ≤ C.1
          · have hchildBranch := (ih marks v N1 (budget - 1) (by omega) hN1 hv1 hm)
            obtain ⟨E, hE, _⟩ := hc.expl
            apply hstep
            intro x hxu hx hfree
            simp only [T', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with (hx | hx) | (hxu' | hxv)
            · exact (hacc x hxu hx (fun h => hfree (ge_freePort_mono
                  (fun e he => hE.sub e (hsub1 e he)) h))).mono
                  (fun a ha => by simp [T', ha])
            · exact (hchildBranch.2 hC x hx hfree).prepend hTroot hmark
                  (fun a ha => by
                  change a ∈ C.2.2.1 at ha
                  simp [T', ha])
            · exact (hxu (w.nodeLabel.injective hxu')).elim
            · have hlabel : w.nodeLabel x ∈ C.2.2.1 := hxv.symm ▸ hchildBranch.1
              exact (hchildBranch.2 hC x hlabel hfree).prepend hTroot hmark
                (fun a ha => by
                  change a ∈ C.2.2.1 at ha
                  simp [T', ha])
          · let S := ((cdfsLoop child marks (obsAt w u) k C.2.1 C.1 T').run w u).1
            have hs : S = (C.1, C.2.1, T') := by cases k <;> simp [S, cdfsLoop, Prog.run, lt_of_not_ge hC]
            change w.nodeLabel u ∈ S.2.2.1 ∧
              (0 ≤ S.1 → ∀ x : Fin w.n, x ≠ u → w.nodeLabel x ∈ S.2.2.1 →
                S.2.1.freePort (w.nodeLabel x) (w.G.degree x) ≠ none →
                CdfsBranch S.2.2.1 marked (d + 2))
            rw [hs]
            exact ⟨hTroot, fun h => (hC h).elim⟩
    have hstart := loop (w.G.degree u) M b ([w.nodeLabel u], []) hb hM hu
      (by simp) (fun x hxu hx _ => (hxu (w.nodeLabel.injective (by simpa using hx))).elim)
    change _ ∧ _ at hstart
    refine ⟨hstart.1, ?_⟩
    intro hpos x hx hfree
    by_cases hxu : x = u
    · subst x
      exact (hfree ((cdfs_gen w (d + 1) marked u M b hb hM hu).2 (by omega) hpos)).elim
    · exact hstart.2 hpos x hxu hx hfree

/-- The small-tree test used in Claim 5.6 after Explore normalization.
If the final CDFS budget is nonnegative and any recorded vertex is incomplete,
every spanning tree on those labels has at least the CDFS depth many edges. -/
theorem cdfs_normalized_min_edges (w : GraphAgentInstance) (depth : ℕ)
    (u : Fin w.n) (M : Map) (b : ℤ) (hb : -1 ≤ b) (hM : MapSub w M)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes)
    (x : Fin w.n)
    (R : ℤ × Map × Tr) (hR : R = ((cdfs (D := w.D) depth [] (obsAt w u) M b).run w u).1)
    (hbudget : 0 ≤ R.1) (hx : w.nodeLabel x ∈ R.2.2.1)
    (hfree : R.2.1.freePort (w.nodeLabel x) (w.G.degree x) ≠ none)
    (T : SimpleGraph R.2.2.1.toFinset) (hT : T.IsTree) :
    depth ≤ Nat.card T.edgeSet := by
  subst R
  obtain ⟨path, hnodup, hlength, hm⟩ :=
    (cdfs_incomplete_branch w depth [] u M b hb hM hu (by simp)).2 hbudget x hx hfree
  have hsub : path.toFinset ⊆ _ := fun a ha => List.mem_toFinset.mpr (hm a (List.mem_toFinset.mp ha)).1
  have hcard := Finset.card_mono hsub
  have hsize := (SimpleGraph.isTree_iff_connected_and_card.mp hT).2
  let labels := ((cdfs (D := w.D) depth [] (obsAt w u) M b).run w u).1.2.2.1.toFinset
  change Nat.card T.edgeSet + 1 = Nat.card (↑labels : Type) at hsize
  rw [Nat.card_eq_fintype_card (α := (↑labels : Type)), Fintype.card_coe] at hsize
  rw [List.toFinset_card_of_nodup hnodup] at hcard
  change path.length ≤ labels.card at hcard
  omega

/-- Conditional Explore insertion certificate. When the raw dart graph is
connected, it can be normalized without changing its label set or root
distances. An incomplete vertex after a nonnegative-budget run implies the
normalized size bound, independently of those distances. -/
theorem cdfs_normalized_output (w : GraphAgentInstance) (depth : ℕ)
    (u : Fin w.n) (M : Map) (b : ℤ) (hb : -1 ≤ b) (hM : MapSub w M)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) :
    let R := ((cdfs (D := w.D) depth [] (obsAt w u) M b).run w u).1
    let labels := R.2.2.1.toFinset
    let G := exploreDartGraph labels R.2.2.2
    G.Connected →
    ∃ root : labels, root.val = w.nodeLabel u ∧
      ∃ darts : List (ℕ × ℕ × ℕ × ℕ), darts.Sublist R.2.2.2 ∧
        let T := exploreDartGraph labels darts
        T.IsTree ∧ (∀ v, T.dist root v = G.dist root v) ∧
        (0 ≤ R.1 → ∀ x : Fin w.n, w.nodeLabel x ∈ R.2.2.1 →
          R.2.1.freePort (w.nodeLabel x) (w.G.degree x) ≠ none →
          depth ≤ Nat.card T.edgeSet) := by
  intro R labels G hG
  have hroot := (cdfs_incomplete_branch w depth [] u M b hb hM hu (by simp)).1
  let root : labels := ⟨w.nodeLabel u, List.mem_toFinset.mpr hroot⟩
  obtain ⟨darts, hdarts, hT, hdist⟩ := explore_normalized_darts labels R.2.2.2 hG root
  refine ⟨root, rfl, darts, hdarts, hT, hdist, ?_⟩
  intro hbudget x hx hfree
  exact cdfs_normalized_min_edges w depth u M b hb hM hu x R rfl hbudget hx hfree _ hT

#print axioms cdfs_normalized_output
#print axioms cdfs_incomplete_branch
#print axioms cdfs_normalized_min_edges

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
