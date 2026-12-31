module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.ExhDefs
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructExploreAct

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), exhausted bound: Explore action

Piece of hub task 2412 ([Bouchard2023Almost], Lemma 5.3, Claim 5.3, PDF p.19-24): invariants for `geTwo_false`.

| source | Lean | status |
|---|---|---|
| one CDFS call of Explore charges new edges of `B_{f+2l-1}` | `geTwo_exh_exploreAct` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- An Explore action at a node of `B_{f+l+l/2-1}` keeps the invariant. -/
theorem geTwo_exh_exploreAct (w : GraphAgentInstance) (f l m0 : ℕ) (M0 : Map) (hl : 2 ≤ l)
    (s : LEState) (x : Fin w.n) (hs : ExhInv w f l M0 m0 s) (hb : 0 ≤ s.1)
    (hx : (w.nodeLabel x, w.G.degree x) ∈ s.2.1.nodes)
    (hxB : BallNode w (f + l + l / 2 - 1) x) :
    (exploreAct (D := w.D) l s (obsAt w x)).endAt w x = x ∧
    ExhInv w f l M0 m0 ((exploreAct (D := w.D) l s (obsAt w x)).run w x).1 ∧
    MapGrows s.2.1 ((exploreAct (D := w.D) l s (obsAt w x)).run w x).1.2.1 := by
  obtain ⟨hend, hinv, hgr⟩ := geTwo_exploreAct_inv w M0 l s x hs.le hb hx
  refine ⟨hend, ⟨hinv, ?_, ?_⟩, hgr⟩
  · by_cases hf : s.2.1.freePort (obsAt w x).1 (obsAt w x).2.1 = none
    · have hE : exploreAct (D := w.D) l s (obsAt w x) = .ret s := by simp [exploreAct, hf]
      rw [hE]
      simpa only [Prog.run] using hs.closed
    · have hE : exploreAct (D := w.D) l s (obsAt w x) =
          Prog.bind (cdfs (D := w.D) (l / 2) [] (obsAt w x) s.2.1 s.1) (fun r =>
            .ret (r.1, r.2.1, s.2.2 ++
              [(r.2.2.1, exploreNormalize r.2.2.1 r.2.2.2 (obsAt w x).1 (l / 2))])) := by
        simp only [exploreAct, hf, ite_false]
      rw [hE]
      simp only [Prog.run_bind, Prog.run, List.append_nil]
      exact geTwo_treesClosed_explore _ _ _ _ _ hs.closed
  · obtain ⟨E, hEg, hEin, hEb⟩ := hs.expl
    by_cases hf : s.2.1.freePort (obsAt w x).1 (obsAt w x).2.1 = none
    · have hE : exploreAct (D := w.D) l s (obsAt w x) = .ret s := by simp [exploreAct, hf]
      rw [hE]
      simp only [Prog.run]
      exact ⟨E, hEg, hEin, hEb⟩
    · have hE : exploreAct (D := w.D) l s (obsAt w x) =
          Prog.bind (cdfs (D := w.D) (l / 2) [] (obsAt w x) s.2.1 s.1) (fun r =>
            .ret (r.1, r.2.1, s.2.2 ++
              [(r.2.2.1, exploreNormalize r.2.2.1 r.2.2.2 (obsAt w x).1 (l / 2))])) := by
        simp only [exploreAct, hf, ite_false]
      obtain ⟨-, -, -, -, E2, hE2a, hnd, hrv, hedges, -, hbd, -⟩ :=
        cdfs_spec w (l / 2) s.1 hb x s.2.1 hs.le.sub hx
      rw [hE]
      simp only [Prog.run_bind, Prog.run, List.append_nil]
      refine ⟨E ++ E2, hEg.append hs.le.sub
        ⟨fun e he => ⟨(hE2a e he).1, (hE2a e he).2.1⟩, hnd, hrv, hedges⟩, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact hEin e he
        · exact (geTwo_explore_edge_radius w f l hl x e.1 e.2 hxB (hE2a e he).2.2.1
            (hE2a e he).2.2.2 (hE2a e he).1).1
      · rw [hbd, hEb, List.length_append]
        push_cast
        omega

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
