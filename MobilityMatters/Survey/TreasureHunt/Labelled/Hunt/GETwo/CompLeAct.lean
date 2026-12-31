module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompDefs
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompLoop
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompExit
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Structure

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), answer true: LocalExpansion at a node of B_f: TreeCover, Progress, Claim 5.4 at boundary nodes

Piece of hub task 2413 ([Bouchard2023Almost], Lemma 5.3, Claims 5.2 and 5.4, PDF p.19-24): invariants for `geTwo_true`.

| source | Lean | status |
|---|---|---|
| LocalExpansion at a node of B_f: TreeCover, Progress, Claim 5.4 at boundary nodes | `geTwo_comp_leAct` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- A node of `B_f` is reachable from the source. -/
theorem geTwo_ballNode_reachable (w : GraphAgentInstance) {f : ℕ} {v : Fin w.n}
    (hv : BallNode w f v) : w.H.Reachable (src w) v := by
  rcases hv with rfl | ⟨p, hp⟩
  · exact SimpleGraph.Reachable.refl _
  · exact hp.2.1

/-- If every port of the node `v` (at distance `f` from the source) is recorded in a map of
`B_f`, then `v` is the only node `x` with `f + dist v x = dist s x`. -/
theorem geTwo_closed_boundary_unique (w : GraphAgentInstance) (f : ℕ) (M0 : Map)
    (hM0 : Represents w M0 f) (v : Fin w.n) (hv : w.H.Reachable (src w) v)
    (hvf : w.H.dist (src w) v = f) (h0 : M0.freePort (w.nodeLabel v) (w.G.degree v) = none)
    (x : Fin w.n) (hvx : w.H.Reachable v x) (hx : f + w.H.dist v x = w.H.dist (src w) x) :
    x = v := by
  by_contra hne
  obtain ⟨c, -, hadj, hdc⟩ := huntMap_predecessor w hvx.symm (Ne.symm hne)
  obtain ⟨p, hp, rfl⟩ := (w.compat _ _).1 hadj
  -- the port `p` of `v` is recorded in `M0`, hence in the ball
  have hd := ge_hasDart_of_none h0 hp
  simp only [Map.hasDart, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨e, he, he1, he2⟩ := hd
  obtain ⟨v', p', hin, rfl⟩ := hM0.mem_dart e he
  have hvv : v' = v := w.nodeLabel.injective (by simpa [dartCode] using he1)
  subst hvv
  have hpp : p' = p := Fin.ext (by simpa [dartCode] using he2)
  subst hpp
  have hnear : w.H.dist (src w) (w.G.nbr v' p') < f := by
    rcases hin.2.2 with h | h
    · omega
    · exact h
  have hrc : w.H.Reachable (src w) (w.G.nbr v' p') := hv.trans hadj.reachable
  have hcx : w.H.Reachable (w.G.nbr v' p') x := hadj.reachable.symm.trans hvx
  have htri := cdfs_dist_trans w hrc hcx
  rw [SimpleGraph.dist_comm (u := x), SimpleGraph.dist_comm (u := x)] at hdc
  omega

theorem geTwo_comp_leAct (w : GraphAgentInstance) (f l : ℕ) (M0 : Map) (hM0 : Represents w M0 f)
    (hl : 2 ≤ l) (s : LEState) (v : Fin w.n) (hs : LEInv w M0 s)
    (hc : TreeCover w (fun x => (w.nodeLabel x, w.G.degree x) ∈ M0.nodes) s) (hb : 0 ≤ s.1)
    (hv : BallNode w f v) :
    TreeCover w (fun x => (w.nodeLabel x, w.G.degree x) ∈ M0.nodes)
      ((leAct (D := w.D) l M0 s (obsAt w v)).run w v).1 ∧
    Progress w s ((leAct (D := w.D) l M0 s (obsAt w v)).run w v).1
      ((leAct (D := w.D) l M0 s (obsAt w v)).run w v).2 ∧
    (w.H.dist (src w) v = f → 0 ≤ ((leAct (D := w.D) l M0 s (obsAt w v)).run w v).1.1 →
      OutRecorded w f l v ((leAct (D := w.D) l M0 s (obsAt w v)).run w v).1.2.1) := by
  have hvr := geTwo_ballNode_reachable w hv
  have hvM0 := hM0.node_mem v hv
  unfold leAct
  by_cases h0 : M0.freePort (obsAt w v).1 (obsAt w v).2.1 = none
  · simp only [h0, ite_true, Prog.run]
    refine ⟨hc, Progress.refl w s, fun hvf _ => ?_⟩
    intro x p hp hvx _ hx
    have hxv := geTwo_closed_boundary_unique w f M0 hM0 v hvr hvf h0 x hvx hx
    subst hxv
    have hd := ge_hasDart_of_none h0 hp
    simp only [Map.hasDart, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hd
    obtain ⟨e, he, he1, he2⟩ := hd
    obtain ⟨v', p', -, rfl⟩ := hM0.mem_dart e he
    have hvv : v' = x := w.nodeLabel.injective (by simpa [dartCode, obsAt] using he1)
    subst hvv
    have hpp : p' = p := Fin.ext (by simpa [dartCode] using he2)
    subst hpp
    exact hs.grows.1 _ he
  · simp only [h0, ite_false]
    let A' : Fin w.n → Prop := fun x => (w.nodeLabel x, w.G.degree x) ∈ M0.nodes ∧ x ≠ v
    have hu' : (w.nodeLabel v, w.G.degree v) ∈ s.2.1.nodes := hs.grows.2 _ hvM0
    have hk : s.1 < ((s.1.toNat + 1 : ℕ) : ℤ) := by
      have := Int.toNat_of_nonneg hb
      push_cast
      omega
    have key : ∀ Ts : List Tr, (∀ T ∈ Ts, ∀ e ∈ T.2, e ∈ s.2.1.edges) →
        (∀ y ∈ treeLabels s.2.2, y ∈ treeLabels Ts) →
        (Incomplete w s.2.1 v → w.nodeLabel v ∈ treeLabels Ts) →
        TreeCover w (fun x => (w.nodeLabel x, w.G.degree x) ∈ M0.nodes)
          ((leLoop (D := w.D) l (s.1.toNat + 1) (obsAt w v) (s.1, s.2.1, Ts)).run w v).1 ∧
        Progress w s ((leLoop (D := w.D) l (s.1.toNat + 1) (obsAt w v) (s.1, s.2.1, Ts)).run w v).1
          ((leLoop (D := w.D) l (s.1.toNat + 1) (obsAt w v) (s.1, s.2.1, Ts)).run w v).2 ∧
        (w.H.dist (src w) v = f →
          0 ≤ ((leLoop (D := w.D) l (s.1.toNat + 1) (obsAt w v) (s.1, s.2.1, Ts)).run w v).1.1 →
          OutRecorded w f l v
            ((leLoop (D := w.D) l (s.1.toNat + 1) (obsAt w v) (s.1, s.2.1, Ts)).run w v).1.2.1) := by
      intro Ts hTs hsub hvT
      have hs1 : LEInv w M0 (s.1, s.2.1, Ts) := ⟨hs.sub, hs.closed, hs.grows, hTs⟩
      have hc1 : TreeCover w A' (s.1, s.2.1, Ts) := by
        intro x hx
        by_cases hxv : x = v
        · subst hxv
          exact Or.inl (hvT hx)
        · rcases hc x hx with h | h
          · exact Or.inl (hsub _ h)
          · exact Or.inr ⟨h, hxv⟩
      obtain ⟨c1, c2, c3⟩ := geTwo_comp_leLoop w M0 l hl A' (s.1.toNat + 1) v (s.1, s.2.1, Ts)
        hs1 hc1 hu' hk
      have hI := (geTwo_leLoop_inv w M0 l (s.1.toNat + 1) v (s.1, s.2.1, Ts) hs1 hu').2.1
      refine ⟨c1.mono fun x hx => hx.1, ⟨c2.1, c2.2.1, c2.2.2⟩, fun hvf hb' => ?_⟩
      exact geTwo_exit_outRecorded w f l M0 hM0 (by omega) v hvr hvf _ hI c1 (c3 hb')
    split_ifs with hcond
    · refine key _ ?_ ?_ ?_
      · intro T hT e he
        rcases List.mem_append.mp hT with hT | hT
        · exact hs.trees T hT e he
        · simp only [List.mem_singleton] at hT
          subst hT
          simp at he
      · intro y hy
        simp only [treeLabels, List.flatMap_append, List.mem_append] at hy ⊢
        exact Or.inl hy
      · intro _
        simp [treeLabels, obsAt]
    · refine key _ hs.trees (fun y hy => hy) ?_
      intro hinc
      have hfp : s.2.1.freePort (obsAt w v).1 (obsAt w v).2.1 ≠ none := hinc.2
      have hany : s.2.2.any (fun T => T.1.contains (obsAt w v).1) = true := by
        by_contra hn
        exact hcond ⟨hfp, hn⟩
      simp only [List.any_eq_true, List.contains_iff_mem] at hany
      obtain ⟨T, hT, hmem⟩ := hany
      simp only [treeLabels, List.mem_flatMap]
      exact ⟨T, hT, by simpa [obsAt] using hmem⟩

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
