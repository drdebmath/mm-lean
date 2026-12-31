module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompDefs
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CompRoute

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), answer true: Claim 5.4 at a boundary node: no target within l means the outward ports are recorded

Piece of hub task 2413 ([Bouchard2023Almost], Lemma 5.3, Claims 5.2 and 5.4, PDF p.19-24): invariants for `geTwo_true`.

| source | Lean | status |
|---|---|---|
| Claim 5.4 at a boundary node: no target within l means the outward ports are recorded | `geTwo_exit_outRecorded` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- One step away: `dist a c ≤ dist a b + 1` for a neighbour `c` of `b`. -/
theorem geTwo_exit_dist_adj (w : GraphAgentInstance) {a b c : Fin w.n} (hr : w.H.Reachable a b)
    (hadj : w.H.Adj b c) : w.H.dist a c ≤ w.H.dist a b + 1 := by
  obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
  have h := w.H.dist_le (q.concat hadj)
  rw [SimpleGraph.Walk.length_concat, hq] at h
  exact h

/-- The triangle inequality along reachable nodes. -/
theorem geTwo_exit_dist_tri (w : GraphAgentInstance) {a b c : Fin w.n} (h1 : w.H.Reachable a b)
    (h2 : w.H.Reachable b c) : w.H.dist a c ≤ w.H.dist a b + w.H.dist b c := by
  obtain ⟨q1, hq1⟩ := h1.exists_walk_length_eq_dist
  obtain ⟨q2, hq2⟩ := h2.exists_walk_length_eq_dist
  have h := w.H.dist_le (q1.append q2)
  rw [SimpleGraph.Walk.length_append, hq1, hq2] at h
  exact h

/-- A node with no free port in a map below `G` has every valid port recorded. -/
theorem geTwo_exit_ports (w : GraphAgentInstance) (N : Map) (hN : MapSub w N) (x : Fin w.n)
    (h : N.freePort (w.nodeLabel x) (w.G.degree x) = none) (p : Fin w.D)
    (hp : p.val < w.G.degree x) : dartCode w x p ∈ N.edges := by
  have hd := ge_hasDart_of_none h hp
  unfold Map.hasDart at hd
  rw [List.any_eq_true] at hd
  obtain ⟨e, he, hep⟩ := hd
  simp only [Bool.and_eq_true, beq_iff_eq] at hep
  obtain ⟨y, q, _, rfl⟩ := hN.dart e he
  have hy : y = x := w.nodeLabel.injective hep.1
  subst hy
  have hq : q = p := Fin.ext hep.2
  subst hq
  exact he

theorem geTwo_exit_outRecorded (w : GraphAgentInstance) (f l : ℕ) (M0 : Map)
    (hM0 : Represents w M0 f) (hl : 1 ≤ l) (v : Fin w.n) (hv : w.H.Reachable (src w) v)
    (hvf : w.H.dist (src w) v = f) (s : LEState) (hs : LEInv w M0 s)
    (hc : TreeCover w (fun x => (w.nodeLabel x, w.G.degree x) ∈ M0.nodes ∧ x ≠ v) s)
    (hnone : leTarget l s.2.1 s.2.2 (w.nodeLabel v) = none) :
    OutRecorded w f l v s.2.1 := by
  -- `1 ≤ l` is not needed: for `l = 0` the conclusion is vacuous
  have _hl := hl
  have hsub := hs.sub
  have hcl := hs.closed
  -- a node beyond `v` on a shortest path from the source is not excused
  have hnot : ∀ x : Fin w.n, w.H.Reachable v x → f + w.H.dist v x = w.H.dist (src w) x →
      ¬ ((w.nodeLabel x, w.G.degree x) ∈ M0.nodes ∧ x ≠ v) := by
    intro x hrx hfx ⟨hxM, hne⟩
    have hd0 : w.H.dist v x ≠ 0 := fun h0 => hne ((hrx.dist_eq_zero_iff.1 h0).symm)
    obtain ⟨x', hb, heq⟩ := hM0.mem_node _ hxM
    have hx' : x' = x := w.nodeLabel.injective (Prod.mk.inj heq).1.symm
    subst hx'
    rcases hb with hsrc | ⟨p, hp, hrs, hd⟩
    · subst hsrc
      rw [SimpleGraph.dist_self] at hfx
      omega
    · rcases hd with hd | hd
      · omega
      · have ha : w.H.Adj x' (w.G.nbr x' p) := (w.compat _ _).2 ⟨p, hp, rfl⟩
        have := geTwo_exit_dist_adj w (hrs.trans ha.reachable) ha.symm
        omega
  -- every port of a known node with a short route from `v` is recorded
  have hports : ∀ (x : Fin w.n) (es : List (ℕ × ℕ × ℕ × ℕ)), GeTwoRoute w s.2.1 v x es →
      es.length ≤ l → (w.nodeLabel x, w.G.degree x) ∈ s.2.1.nodes →
      ¬ ((w.nodeLabel x, w.G.degree x) ∈ M0.nodes ∧ x ≠ v) →
      ∀ p : Fin w.D, p.val < w.G.degree x → dartCode w x p ∈ s.2.1.edges := by
    intro x es hr hlen hxN hnx p hp
    by_cases hfree : s.2.1.freePort (w.nodeLabel x) (w.G.degree x) = none
    · exact geTwo_exit_ports w _ hsub x hfree p hp
    · rcases hc x ⟨hxN, hfree⟩ with ht | hA
      · exact absurd hnone
          (geTwo_leTarget_ne_none w l s.2.1 hsub s.2.2 v x es hr hlen ht hxN hfree)
      · exact absurd hA hnx
  -- induction on the distance from `v`: the entry is known and there is a short route
  have key : ∀ d (x : Fin w.n), w.H.Reachable v x → w.H.dist v x = d →
      f + d = w.H.dist (src w) x → d ≤ l →
      (w.nodeLabel x, w.G.degree x) ∈ s.2.1.nodes ∧
        ∃ es, GeTwoRoute w s.2.1 v x es ∧ es.length ≤ d := by
    intro d
    induction d with
    | zero =>
      intro x hr hd _ _
      have hvx : v = x := hr.dist_eq_zero_iff.1 hd
      subst hvx
      exact ⟨hs.grows.2 _ (hM0.node_mem v (ballNode_of_dist_le w hv (le_of_eq hvf))),
        [], .nil _, le_refl _⟩
    | succ d ih =>
      intro x hr hd hf hdl
      have hne : x ≠ v := by
        rintro rfl
        rw [SimpleGraph.dist_self] at hd
        omega
      obtain ⟨y, hry, hadj, hy⟩ := huntMap_predecessor w hr hne
      have hdy : w.H.dist v y = d := by omega
      have h1 := geTwo_exit_dist_tri w hv hry
      have h2 := geTwo_exit_dist_adj w (hv.trans hry) hadj.symm
      have hfy : f + d = w.H.dist (src w) y := by omega
      obtain ⟨hyN, es, hrt, hlen⟩ := ih y hry hdy hfy (by omega)
      obtain ⟨q, hq, hnbr⟩ := (w.compat y x).1 hadj.symm
      have he := hports y es hrt (by omega) hyN (hnot y hry (by omega)) q hq
      subst hnbr
      refine ⟨hcl _ _ (hsub.symm y q he), es ++ [dartCode w y q],
        hrt.append (.cons hq he (.nil _)), ?_⟩
      simp only [List.length_append, List.length_singleton]
      omega
  intro x p hp hrx hlt heq
  obtain ⟨hxN, es, hrt, hlen⟩ := key _ x hrx rfl heq (by omega)
  exact hports x es hrt (by omega) hxN (hnot x hrx heq) p hp

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
