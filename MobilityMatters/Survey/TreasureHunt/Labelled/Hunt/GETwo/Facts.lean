module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Cdfs

@[expose] public section

/-!
# Complete maps and the nodes visited by Explore

| Source | Lean | Status |
|---|---|---|
| Algorithm 4 on a complete initial map | `geTwo_complete` | PROVED |
| Algorithm 8, lines 6–7, the starting node of each CDFS is entered | `geTwo_cdfs_start_visited` | PROVED |
| Claim 5.7, number of visited nodes from the total CDFS traversal count | `geTwo_explored_node_count` | PROVED (given the count in Claim 5.3) |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- If there is no incomplete node, Algorithm 4 has no local expansion to run.
Every reachable vertex already belongs to the original ball, and every one of its
valid ports is recorded, at any requested radius. -/
theorem geTwo_complete (w : GraphAgentInstance) (M : Map) (f k : ℕ)
    (hM : Represents w M f) (hc : M.complete = true) :
    MapContains w M k ∧ ∀ v, BallNode w k v → BallNode w f v := by
  have hold (v : Fin w.n) (hv : BallNode w k v) : BallNode w f v :=
    ballNode_of_complete w hM hc (trim_ballNode_dist w hv).1
  refine ⟨⟨fun v hv => hM.node_mem _ (hold v hv), ?_⟩, hold⟩
  intro v p hp
  have hn := hM.node_mem v (hold v (Or.inr ⟨p, hp⟩))
  have hall := List.all_eq_true.mp hc _ hn
  obtain ⟨e, he, hcode⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall p.val
    (List.mem_range.mpr hp.1))
  obtain ⟨u, q, _, rfl⟩ := hM.mem_dart e he
  have h : w.nodeLabel u = w.nodeLabel v ∧ q.val = p.val := by
    simpa only [dartCode, Bool.and_eq_true, beq_iff_eq] using hcode
  have huv : u = v := w.nodeLabel.injective h.1
  have hqp : q = p := Fin.ext h.2
  simpa only [huv, hqp] using he

/-- Every CDFS invoked by Explore at an incomplete node enters that node on
its return. This includes the final call that exhausts the budget. -/
theorem geTwo_cdfs_start_visited (w : GraphAgentInstance) (u : Fin w.n) (M : Map)
    (l : ℕ) (b : ℤ) (hl : 1 ≤ l) (hb : 0 ≤ b) (hM : MapSub w M)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) (p : ℕ)
    (hp : M.freePort (w.nodeLabel u) (w.G.degree u) = some p) :
    u ∈ ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).2 := by
  have hd := (cdfs_freePort_some hp).1
  have hD := lt_of_lt_of_le hd (w.G.degree_le u)
  have hne : ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).2 ≠ [] := by
    cases l with
    | zero => omega
    | succ j =>
      change ((cdfsLoop _ _ (obsAt w u) (w.G.degree u) M b _).run w u).2 ≠ []
      cases hg : w.G.degree u with
      | zero => omega
      | succ d =>
        have hp' : M.freePort (obsAt w u).1 (obsAt w u).2.1 = some p := hp
        simp [cdfsLoop, not_lt.mpr hb, hp', hD, Prog.run]
  have hend := (cdfs_spec w l b hb u M hM hu).1
  unfold Prog.endAt at hend
  rw [List.getLast?_eq_some_getLast hne] at hend
  exact (congrArg (fun x => x ∈ ((cdfs (D := w.D) l [] (obsAt w u) M b).run w u).2)
    hend).mp (List.getLast_mem hne)

/-- Claim 5.7 from Claim 5.3's count of CDFS traversals. Each call starts
at an incomplete node, so its start also appears in its list of entered nodes.
Counting distinct nodes of the union therefore costs at most the total number
of traversals, even if the explored subgraph is disconnected. -/
theorem geTwo_explored_node_count {V : Type} [DecidableEq V]
    (calls : List (V × List V)) (H : ℕ) (hstart : ∀ c ∈ calls, c.1 ∈ c.2)
    (hcost : (calls.flatMap Prod.snd).length = 2 * H) :
    (calls.flatMap (fun c => c.1 :: c.2)).toFinset.card ≤ 2 * H := by
  have heq : (calls.flatMap (fun c => c.1 :: c.2)).toFinset =
      (calls.flatMap Prod.snd).toFinset := by
    ext v
    simp only [List.mem_toFinset, List.mem_flatMap]
    constructor
    · rintro ⟨c, hc, hv⟩
      exact ⟨c, hc, (List.mem_cons.mp hv).elim (fun he => he ▸ hstart c hc) id⟩
    · rintro ⟨c, hc, hv⟩
      exact ⟨c, hc, List.mem_cons_of_mem _ hv⟩
  rw [heq, ← hcost]
  exact List.toFinset_card_le _

#print axioms geTwo_complete
#print axioms geTwo_cdfs_start_visited
#print axioms geTwo_explored_node_count

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
