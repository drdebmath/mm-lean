module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompDefs
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompRoute
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompTrees
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompExplore
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Structure

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), answer true: LocalExpansion loop: TreeCover, Progress, and exit with no target when the bound stays >= 0

Piece of hub task 2413 ([Bouchard2023Almost], Lemma 5.3, Claims 5.2 and 5.4, PDF p.19-24): invariants for `geTwo_true`.

| source | Lean | status |
|---|---|---|
| LocalExpansion loop: TreeCover, Progress, and exit with no target when the bound stays >= 0 | `geTwo_comp_leLoop` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

theorem geTwo_comp_leLoop (w : GraphAgentInstance) (M0 : Map) (l : ℕ) (hl : 2 ≤ l)
    (A : Fin w.n → Prop) :
    ∀ (k : ℕ) (u : Fin w.n) (s : LEState), LEInv w M0 s → TreeCover w A s →
      (w.nodeLabel u, w.G.degree u) ∈ s.2.1.nodes → s.1 < (k : ℤ) →
      TreeCover w A ((leLoop (D := w.D) l k (obsAt w u) s).run w u).1 ∧
      Progress w s ((leLoop (D := w.D) l k (obsAt w u) s).run w u).1
        ((leLoop (D := w.D) l k (obsAt w u) s).run w u).2 ∧
      (0 ≤ ((leLoop (D := w.D) l k (obsAt w u) s).run w u).1.1 →
        leTarget l ((leLoop (D := w.D) l k (obsAt w u) s).run w u).1.2.1
          ((leLoop (D := w.D) l k (obsAt w u) s).run w u).1.2.2 (w.nodeLabel u) = none) := by
  intro k
  induction k with
  | zero =>
    intro u s _ _ _ hk
    simp only [leLoop, Prog.run]
    exact ⟨‹_›, Progress.refl w s, fun h => absurd hk (by push_cast; omega)⟩
  | succ k ih =>
    intro u s hs hc hu hk
    by_cases hneg : s.1 < 0
    · simp only [leLoop, hneg, ite_true, Prog.run]
      exact ⟨hc, Progress.refl w s, fun h => absurd h (by omega)⟩
    cases ht : leTarget l s.2.1 s.2.2 (obsAt w u).1 with
    | none =>
      simp only [leLoop, hneg, ite_false, ht, Prog.run]
      exact ⟨hc, Progress.refl w s, fun _ => ht⟩
    | some route =>
      obtain ⟨v, hr, hv, hfree⟩ :=
        geTwo_leTarget_some w l s.2.1 hs.sub hs.closed s.2.2 u hu route ht
      have hf := geTwo_followRoute_spec hr
      simp only at hf
      obtain ⟨f1, f2, -⟩ := hf
      have hP := geTwo_pruneAt_darts l s.2.2 (obsAt w v).1
      have hs1 : LEInv w M0 (s.1, s.2.1, (pruneAt l s.2.2 (obsAt w v).1).1) := by
        refine ⟨hs.sub, hs.closed, hs.grows, fun T hT e he => ?_⟩
        obtain ⟨T0, hT0, he0⟩ := hP.1 T hT e he
        exact hs.trees T0 hT0 e he0
      have hc1 : TreeCover w A (s.1, s.2.1, (pruneAt l s.2.2 (obsAt w v).1).1) := by
        intro x hx
        exact (hc x hx).imp_left (geTwo_pruneAt_labels l s.2.2 _ _)
      have hT : ∀ e ∈ (pruneAt l s.2.2 (obsAt w v).1).2.2, e ∈ s.2.1.edges := by
        intro e he
        obtain ⟨T0, hT0, he0⟩ := hP.2 e he
        exact hs.trees T0 hT0 e he0
      obtain ⟨e1, e2, e3⟩ := geTwo_exploreProg_inv w M0 l _ v _ hs1 hT hv
      obtain ⟨x1, x2, x3⟩ := geTwo_comp_exploreProg w M0 l hl A _ v _ hs1 hc1 hT hv
      have hlt := x3 (by simp only; omega) hfree
      have hg := geTwo_followRoute_spec (geTwo_returnRoute_spec hs.sub hr)
      simp only at hg
      obtain ⟨g1, -, -⟩ := hg
      set s' := ((exploreProg (D := w.D) l (pruneAt l s.2.2 (obsAt w v).1).2 (obsAt w v)
        (s.1, s.2.1, (pruneAt l s.2.2 (obsAt w v).1).1)).run w v).1 with hs'
      have hs2 : LEInv w M0 (s'.1, s'.2.1, trMerge (trKeepIncomplete s'.2.1 s'.2.2)) := by
        refine ⟨e2.sub, e2.closed, e2.grows, fun T hT e he => ?_⟩
        obtain ⟨T0, hT0, he0⟩ := geTwo_trMerge_darts _ T hT e he
        exact e2.trees T0 (List.mem_filter.mp hT0).1 e he0
      have hc2 : TreeCover w A (s'.1, s'.2.1, trMerge (trKeepIncomplete s'.2.1 s'.2.2)) := by
        intro x hx
        refine (x1 x hx).imp_left fun hl' => ?_
        exact geTwo_keepMerge_labels _ _ _ hl'
          ((geTwo_incompleteAt_iff w _ e2.sub x hx.1).2 hx.2)
      have hu2 := e3.2 _ hu
      have hk2 : (s'.1, s'.2.1, trMerge (trKeepIncomplete s'.2.1 s'.2.2)).1 < (k : ℤ) := by
        simp only at hlt ⊢
        push_cast at hk
        omega
      obtain ⟨i1, i2, i3⟩ := ih u _ hs2 hc2 hu2 hk2
      have p0 : Progress w s (s.1, s.2.1, (pruneAt l s.2.2 (obsAt w v).1).1) [] :=
        ⟨le_refl _, MapGrows.refl _, fun _ h => Or.inl h⟩
      have p2 : Progress w s' (s'.1, s'.2.1, trMerge (trKeepIncomplete s'.2.1 s'.2.2)) [] :=
        ⟨le_refl _, MapGrows.refl _, fun _ h => Or.inl h⟩
      have pall := ((p0.trans x2).trans p2).trans i2
      simp only [leLoop, hneg, ite_false, ht]
      rw [Prog.run_bind, f1, f2, Prog.run_bind, e1, Prog.run_bind, g1]
      refine ⟨i1, pall.weaken ?_, i3⟩
      intro y hy
      simp only [List.nil_append, List.append_nil, List.mem_append] at hy ⊢
      tauto

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
