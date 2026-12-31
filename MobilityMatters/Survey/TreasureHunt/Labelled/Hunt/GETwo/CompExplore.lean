module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompDefs
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompTour
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompExploreAct
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Structure

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), answer true: Explore over a pruned tree keeps TreeCover and Progress, and spends budget at an incomplete root

Piece of hub task 2413 ([Bouchard2023Almost], Lemma 5.3, Claims 5.2 and 5.4, PDF p.19-24): invariants for `geTwo_true`.

| source | Lean | status |
|---|---|---|
| Explore over a pruned tree keeps TreeCover and Progress, and spends budget at an incomplete root | `geTwo_comp_exploreProg` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

theorem geTwo_comp_exploreProg (w : GraphAgentInstance) (M0 : Map) (l : ℕ) (hl : 2 ≤ l)
    (A : Fin w.n → Prop) (T : Tr) (v : Fin w.n) (s : LEState) (hs : LEInv w M0 s)
    (hc : TreeCover w A s) (hT : ∀ e ∈ T.2, e ∈ s.2.1.edges)
    (hv : (w.nodeLabel v, w.G.degree v) ∈ s.2.1.nodes) :
    TreeCover w A ((exploreProg (D := w.D) l T (obsAt w v) s).run w v).1 ∧
    Progress w s ((exploreProg (D := w.D) l T (obsAt w v) s).run w v).1
      ((exploreProg (D := w.D) l T (obsAt w v) s).run w v).2 ∧
    (0 ≤ s.1 → s.2.1.freePort (w.nodeLabel v) (w.G.degree v) ≠ none →
      ((exploreProg (D := w.D) l T (obsAt w v) s).run w v).1.1 < s.1) := by
  have hreal : ∀ e ∈ (trMap T (obsAt w v).1).edges, e ∈ s.2.1.edges :=
    fun e he => geTwo_trDarts_sub w hs.sub hT he
  obtain ⟨-, hwalk⟩ := geTwo_dfsTour_walk w (trMap T (obsAt w v).1)
    (fun e he => hs.sub.dart e (hreal e he)) v rfl
  obtain ⟨rest, hfull⟩ : ∃ rest, (dfsTour (trMap T (obsAt w v).1)
      ((trMap T (obsAt w v).1).edges.length + 1) [] (trMap T (obsAt w v).1).root).1 =
        TourItem.visit :: rest := ⟨_, rfl⟩
  have hP : exploreProg (D := w.D) l T (obsAt w v) s =
      runTour (exploreAct (D := w.D) l) exploreStop (TourItem.visit :: rest) (obsAt w v) s := by
    rw [← hfull]; rfl
  rw [hfull] at hwalk
  rw [hP]
  have key := geTwo_tour_progress w (exploreAct (D := w.D) l) exploreStop
    (fun s' => LEInv w M0 s' ∧ MapGrows s.2.1 s'.2.1 ∧ TreeCover w A s')
    (fun u => u = v ∨ ∃ y p, dartCode w y p ∈ (trMap T (obsAt w v).1).edges ∧ u = w.G.nbr y p)
    (Progress w) (fun _ _ => True) (Progress.refl w)
    (fun _ _ _ _ _ h h' => Progress.trans h h') (fun _ _ _ _ h ht => Progress.weaken h ht)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (by
      intro u s' hu hI hstop
      have hb : 0 ≤ s'.1 := by simpa [exploreStop] using hstop
      have hentry : (w.nodeLabel u, w.G.degree u) ∈ s'.2.1.nodes := by
        rcases hu with rfl | ⟨y, p, hyp, rfl⟩
        · exact hI.2.1.2 _ hv
        · have hd : dartCode w y p ∈ s'.2.1.edges := hI.2.1.1 _ (hreal _ hyp)
          exact hI.1.closed _ _ (hI.1.sub.symm y p hd)
      obtain ⟨h1, h2, h3⟩ := geTwo_exploreAct_inv w M0 l s' u hI.1 hb hentry
      obtain ⟨c1, c2, -⟩ := geTwo_comp_exploreAct w M0 l A s' u hI.1 hI.2.2 hb hentry
      exact ⟨h1, ⟨h2, hI.2.1.trans h3, c1⟩, c2, trivial⟩)
  obtain ⟨-, k2, k3, -⟩ := key _ v s ⟨hs, MapGrows.refl _, hc⟩ hwalk
  refine ⟨k2.2.2, k3, fun hb hf => ?_⟩
  have hstop : exploreStop s = false := by simp [exploreStop]; omega
  have hR : runTour (exploreAct (D := w.D) l) exploreStop (TourItem.visit :: rest) (obsAt w v) s =
      Prog.bind (exploreAct (D := w.D) l s (obsAt w v))
        (fun s' => runTour (exploreAct (D := w.D) l) exploreStop rest (obsAt w v) s') := by
    simp only [runTour, hstop, Bool.false_eq_true, ite_false]
  obtain ⟨e1, e2, e3⟩ := geTwo_exploreAct_inv w M0 l s v hs hb hv
  obtain ⟨c1, -, c3⟩ := geTwo_comp_exploreAct w M0 l A s v hs hc hb hv
  obtain ⟨-, -, r3, -⟩ := key rest v _ ⟨e2, e3, c1⟩
    (fun u hu => hwalk u (List.mem_cons_of_mem _ hu))
  rw [hR, Prog.run_bind, e1]
  exact lt_of_le_of_lt r3.1 (c3 hl hf)

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
