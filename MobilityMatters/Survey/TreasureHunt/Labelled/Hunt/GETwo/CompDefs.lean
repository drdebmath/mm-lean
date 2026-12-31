module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructInv

@[expose] public section

/-!
# Treasure hunt with labelled nodes: GlobalExpansion(l >= 2), answer true: invariant definitions; CDFS records new nodes only when entered and in its tree

Piece of hub task 2413 ([Bouchard2023Almost], Lemma 5.3, Claims 5.2 and 5.4, PDF p.19-24): invariants for `geTwo_true`.

| source | Lean | status |
|---|---|---|
| invariants of Claims 5.2 and 5.4 | `Incomplete`, `treeLabels`, `TreeCover`, `Progress`, `OutRecorded`, `Progress.refl`, `Progress.trans`, `Progress.weaken`, `TreeCover.mono` | DEFINED / PROVED |
| auxiliary for Claims 5.2 and 5.4: a CDFS call with no marked label ends with budget at most `b`, and every node entry of its final map is in `M` or belongs to a node in its trace whose label is in its tree | `geTwo_cdfs_newNodes` | PROVED |
| generalised form, any starting tree list | `geTwo_cdfs_newNodes_gen` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The node `v` is known in `N` (its entry is recorded) and has a free port. -/
def Incomplete (w : GraphAgentInstance) (N : Map) (v : Fin w.n) : Prop :=
  (w.nodeLabel v, w.G.degree v) ∈ N.nodes ∧ N.freePort (w.nodeLabel v) (w.G.degree v) ≠ none

/-- The labels of the trees of `Ts`. -/
def treeLabels (Ts : List Tr) : List ℕ := Ts.flatMap (·.1)

/-- Claim 5.2 for the state `s`: every incomplete node is a node of a tree, or is excused by `A`. -/
def TreeCover (w : GraphAgentInstance) (A : Fin w.n → Prop) (s : LEState) : Prop :=
  ∀ v, Incomplete w s.2.1 v → w.nodeLabel v ∈ treeLabels s.2.2 ∨ A v

/-- A run from `s` to `s'` entering the nodes `t`: the bound does not increase, the map grows,
and every new node entry is the entry of an entered node. -/
def Progress (w : GraphAgentInstance) (s s' : LEState) (t : List (Fin w.n)) : Prop :=
  s'.1 ≤ s.1 ∧ MapGrows s.2.1 s'.2.1 ∧
    ∀ v, (w.nodeLabel v, w.G.degree v) ∈ s'.2.1.nodes →
      (w.nodeLabel v, w.G.degree v) ∈ s.2.1.nodes ∨ v ∈ t

/-- Claim 5.4 at the node `v` (at distance `f` from the source): every port of every node `x`
at distance `< f + l` with a shortest path from the source through `v` is a recorded dart. -/
def OutRecorded (w : GraphAgentInstance) (f l : ℕ) (v : Fin w.n) (N : Map) : Prop :=
  ∀ (x : Fin w.n) (p : Fin w.D), p.val < w.G.degree x → w.H.Reachable v x →
    w.H.dist (src w) x < f + l → f + w.H.dist v x = w.H.dist (src w) x →
    dartCode w x p ∈ N.edges

/-- The trivial run from `s` to `s`, entering no node, is a `Progress` run: the bound is
unchanged, `MapGrows` is reflexive (`MapGrows.refl`), and every node entry of `s` is already
recorded in `s`, so the second disjunct of the last clause is not needed. It is the identity
element of `Progress.trans` and the base case of a chain of runs that proves nothing new. -/
theorem Progress.refl (w : GraphAgentInstance) (s : LEState) : Progress w s s [] :=
  ⟨le_refl _, MapGrows.refl _, fun _ h => Or.inl h⟩

/-- `Progress` runs compose: a run from `s1` to `s2` entering the nodes `t1`, followed by a run
from `s2` to `s3` entering `t2`, is a run from `s1` to `s3` entering `t1 ++ t2`. The budget
clause composes by transitivity of `≤`, the map-growth clause by `MapGrows.trans`, and a node
entry recorded in `s3` is either recorded in `s2` — hence recorded in `s1` or entered in `t1` —
or was entered in `t2`. -/
theorem Progress.trans {w : GraphAgentInstance} {s1 s2 s3 : LEState} {t1 t2 : List (Fin w.n)}
    (h : Progress w s1 s2 t1) (h' : Progress w s2 s3 t2) : Progress w s1 s3 (t1 ++ t2) :=
  ⟨le_trans h'.1 h.1, h.2.1.trans h'.2.1, fun v hv =>
    (h'.2.2 v hv).elim (fun h2 => (h.2.2 v h2).elim Or.inl
      (fun ht => Or.inr (List.mem_append_left _ ht))) (fun ht => Or.inr (List.mem_append_right _ ht))⟩

/-- The entered list of a `Progress` run may be enlarged: if every node of `t` is a node of `t'`,
the same run is a `Progress` run entering `t'`. The bound and map-growth clauses are unchanged;
in the last clause an entered node of `t` is an entered node of `t'` by `ht`. -/
theorem Progress.weaken {w : GraphAgentInstance} {s s' : LEState} {t t' : List (Fin w.n)}
    (h : Progress w s s' t) (ht : ∀ x ∈ t, x ∈ t') : Progress w s s' t' :=
  ⟨h.1, h.2.1, fun v hv => (h.2.2 v hv).imp_right (ht v)⟩

/-- Claim 5.2 is monotone in the excuse predicate: if `A` excuses only nodes that `B` excuses, a
tree cover excused by `A` is a tree cover excused by `B`. It lets an invariant proved with the
stronger excuse of one phase be read with the excuse of the caller. -/
theorem TreeCover.mono {w : GraphAgentInstance} {A B : Fin w.n → Prop} {s : LEState}
    (h : TreeCover w A s) (hAB : ∀ v, A v → B v) : TreeCover w B s :=
  fun v hv => (h v hv).imp_right (hAB v)

/-- Generalisation of `geTwo_cdfs_newNodes` over the marked labels (whose entries are in the map). -/
theorem geTwo_cdfs_newNodes_gen (w : GraphAgentInstance) (depth : ℕ) :
    ∀ (marked : List ℕ) (u : Fin w.n) (M : Map) (b : ℤ),
      -1 ≤ b → MapSub w M → (w.nodeLabel u, w.G.degree u) ∈ M.nodes →
      (∀ x ∈ marked, ∃ v : Fin w.n, x = w.nodeLabel v ∧
        (w.nodeLabel v, w.G.degree v) ∈ M.nodes) →
      ((cdfs (D := w.D) depth marked (obsAt w u) M b).run w u).1.1 ≤ b ∧
      ∀ v, (w.nodeLabel v, w.G.degree v) ∈
          ((cdfs (D := w.D) depth marked (obsAt w u) M b).run w u).1.2.1.nodes →
        (w.nodeLabel v, w.G.degree v) ∈ M.nodes ∨
          (v ∈ ((cdfs (D := w.D) depth marked (obsAt w u) M b).run w u).2 ∧
            w.nodeLabel v ∈ ((cdfs (D := w.D) depth marked (obsAt w u) M b).run w u).1.2.2.1) := by
  induction depth with
  | zero =>
    intro marked u M b _ _ _ _
    exact ⟨le_refl _, fun v hv => Or.inl hv⟩
  | succ d ih =>
    intro marked u M b hb hM hu hmk
    let marks := w.nodeLabel u :: marked
    let child : Obs → List ℕ → Map → ℤ → Prog w.D (ℤ × Map × Tr) :=
      fun o mk N budget => cdfs d mk o N budget
    have loop : ∀ (k : ℕ) (N : Map) (budget : ℤ) (T : Tr),
        -1 ≤ budget → MapSub w N → (w.nodeLabel u, w.G.degree u) ∈ N.nodes →
        (∀ x ∈ marks, ∃ v : Fin w.n, x = w.nodeLabel v ∧
          (w.nodeLabel v, w.G.degree v) ∈ N.nodes) →
        ((cdfsLoop child marks (obsAt w u) k N budget T).run w u).1.1 ≤ budget ∧
        (∀ x ∈ T.1, x ∈ ((cdfsLoop child marks (obsAt w u) k N budget T).run w u).1.2.2.1) ∧
        ∀ v, (w.nodeLabel v, w.G.degree v) ∈
            ((cdfsLoop child marks (obsAt w u) k N budget T).run w u).1.2.1.nodes →
          (w.nodeLabel v, w.G.degree v) ∈ N.nodes ∨
            (v ∈ ((cdfsLoop child marks (obsAt w u) k N budget T).run w u).2 ∧
              w.nodeLabel v ∈
                ((cdfsLoop child marks (obsAt w u) k N budget T).run w u).1.2.2.1) := by
      intro k
      induction k with
      | zero =>
        intro N budget T _ _ _ _
        exact ⟨le_refl _, fun _ h => h, fun v hv => Or.inl hv⟩
      | succ k step =>
        intro N budget T hb' hN hu' hmk'
        by_cases hneg : budget < 0
        · simp only [cdfsLoop, hneg, ite_true, Prog.run]
          exact ⟨le_refl _, fun _ h => h, fun v hv => Or.inl hv⟩
        have hfpdef : N.freePort (obsAt w u).1 (obsAt w u).2.1 =
            N.freePort (w.nodeLabel u) (w.G.degree u) := rfl
        rcases hfp : N.freePort (w.nodeLabel u) (w.G.degree u) with _ | p
        · simp only [cdfsLoop, hneg, ite_false, hfpdef, hfp, Prog.run]
          exact ⟨le_refl _, fun _ h => h, fun v hv => Or.inl hv⟩
        obtain ⟨hpd, _⟩ := cdfs_freePort_some hfp
        have hp : p < w.D := hpd.trans_le (w.G.degree_le u)
        have hq : (obsAt w u).2.2.getD p 0 < w.D := by
          rw [cdfs_obs_getD w u p hp]
          exact (w.G.rev u ⟨p, hp⟩).isLt
        have hqf : (⟨(obsAt w u).2.2.getD p 0, hq⟩ : Fin w.D) = w.G.rev u ⟨p, hp⟩ :=
          Fin.ext (cdfs_obs_getD w u p hp)
        simp only [cdfsLoop, hneg, ite_false, hfpdef, hfp, hp, dite_true, Prog.run, hq, hqf]
        have hN1 := cdfs_addEdge_sub w N hN u p hp hpd
        have hnodes := cdfs_addEdge_nodes w N hN u p hp
        have hu1 := (hnodes _).2 (Or.inl hu')
        have hv1 := (hnodes (w.nodeLabel (w.G.nbr u ⟨p, hp⟩),
          w.G.degree (w.G.nbr u ⟨p, hp⟩))).2 (Or.inr rfl)
        have hmk1 : ∀ x ∈ marks, ∃ v : Fin w.n, x = w.nodeLabel v ∧
            (w.nodeLabel v, w.G.degree v) ∈
              (N.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))).nodes := by
          intro x hx
          obtain ⟨v, h1, h2⟩ := hmk' x hx
          exact ⟨v, h1, (hnodes _).2 (Or.inl h2)⟩
        have hback := w.G.rev_spec u ⟨p, hp⟩ hpd
        by_cases hm : (obsAt w (w.G.nbr u ⟨p, hp⟩)).1 ∈ marks
        · simp only [hm, ite_true, Prog.run, hback]
          obtain ⟨h1, h2, h3⟩ := step _ (budget - 1) T (by omega) hN1 hu1 hmk1
          refine ⟨by omega, h2, fun v hv => ?_⟩
          rcases h3 v hv with h | ⟨ht, hl⟩
          · rcases (hnodes _).1 h with h | h
            · exact Or.inl h
            · left
              have hvn : v = w.G.nbr u ⟨p, hp⟩ := w.nodeLabel.injective (Prod.mk.inj h).1
              obtain ⟨v', hv'1, hv'2⟩ := hmk' _ hm
              have hv' : w.G.nbr u ⟨p, hp⟩ = v' :=
                w.nodeLabel.injective (by simpa [obsAt] using hv'1)
              rw [hvn, hv']
              exact hv'2
          · exact Or.inr ⟨by simp [ht], hl⟩
        · simp only [hm, ite_false]
          obtain ⟨_, hct⟩ := ih marks (w.G.nbr u ⟨p, hp⟩) _ (budget - 1) (by omega) hN1 hv1 hmk1
          have hc := (cdfs_gen w d marks (w.G.nbr u ⟨p, hp⟩) _ (budget - 1) (by omega) hN1 hv1).1
          have hend : Prog.endAt w (child (obsAt w (w.G.nbr u ⟨p, hp⟩)) marks
              (N.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))) (budget - 1))
              (w.G.nbr u ⟨p, hp⟩) = w.G.nbr u ⟨p, hp⟩ := hc.ends
          rw [Prog.run_bind, hend]
          simp only [Prog.run, hback]
          obtain ⟨E, _, _, _, hEb⟩ := hc.expl
          have hmk2 : ∀ x ∈ marks, ∃ v : Fin w.n, x = w.nodeLabel v ∧
              (w.nodeLabel v, w.G.degree v) ∈
                ((child (obsAt w (w.G.nbr u ⟨p, hp⟩)) marks
                  (N.addEdge (obsAt w u) p (obsAt w (w.G.nbr u ⟨p, hp⟩))) (budget - 1)).run w
                    (w.G.nbr u ⟨p, hp⟩)).1.2.1.nodes := by
            intro x hx
            obtain ⟨v, h1, h2⟩ := hmk1 x hx
            exact ⟨v, h1, (hc.nodes _).2 (Or.inl h2)⟩
          obtain ⟨h1, h2, h3⟩ := step _ _ _ hc.low hc.sub ((hc.nodes _).2 (Or.inl hu1)) hmk2
          refine ⟨by simp only [child] at hEb h1 ⊢; omega, fun x hx => h2 x (by simp [hx]),
            fun v hv => ?_⟩
          rcases h3 v hv with h | ⟨ht, hl⟩
          · rcases hct v h with h | ⟨ht, hl⟩
            · rcases (hnodes _).1 h with h | h
              · exact Or.inl h
              · right
                have hvn : v = w.G.nbr u ⟨p, hp⟩ := w.nodeLabel.injective (Prod.mk.inj h).1
                subst hvn
                exact ⟨List.mem_cons_self .., h2 _ (by simp [obsAt])⟩
            · exact Or.inr ⟨List.mem_cons_of_mem _ (List.mem_append_left _ ht),
                h2 _ (List.mem_append_left _ (List.mem_append_right _ hl))⟩
          · exact Or.inr ⟨List.mem_cons_of_mem _
              (List.mem_append_right _ (List.mem_cons_of_mem _ ht)), hl⟩
    have hmk0 : ∀ x ∈ marks, ∃ v : Fin w.n, x = w.nodeLabel v ∧
        (w.nodeLabel v, w.G.degree v) ∈ M.nodes := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨u, rfl, hu⟩
      · exact hmk x hx
    obtain ⟨h1, _, h3⟩ := loop (w.G.degree u) M b ([w.nodeLabel u], []) hb hM hu hmk0
    exact ⟨h1, h3⟩

/-- Auxiliary budget and entry lemma for Claims 5.2 and 5.4 (it does not itself state
`TreeCover` or `OutRecorded`). Hypotheses: `hb : -1 ≤ b` on the initial budget, `hM : MapSub w M`
(`M ⊆ G`: the root of `M` is the source, its node entries and darts are real ones of the graph,
and its darts are closed under reversal), and `hu`: the entry `(nodeLabel u, degree u)`
of the start node `u` is recorded in `M`. Let `run` be the run from `u` of the `cdfs` call of the
given `depth` with no marked label, on `M` with budget `b`. Then
1. the final budget is at most `b`: `run.1.1 ≤ b`;
2. for every node `v`, if `(nodeLabel v, degree v)` is a node entry of the final map `run.1.2.1`,
   then `(nodeLabel v, degree v) ∈ M.nodes`, or `v ∈ run.2` (the nodes the run enters) and
   `nodeLabel v ∈ run.1.2.2.1` (the labels of the tree the call returns).
This is `geTwo_cdfs_newNodes_gen` with the empty marked list. -/
theorem geTwo_cdfs_newNodes (w : GraphAgentInstance) (depth : ℕ) (u : Fin w.n) (M : Map)
    (b : ℤ) (hb : -1 ≤ b) (hM : MapSub w M) (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) :
    ((cdfs (D := w.D) depth [] (obsAt w u) M b).run w u).1.1 ≤ b ∧
    ∀ v, (w.nodeLabel v, w.G.degree v) ∈ ((cdfs (D := w.D) depth [] (obsAt w u) M b).run w u).1.2.1.nodes →
      (w.nodeLabel v, w.G.degree v) ∈ M.nodes ∨
        (v ∈ ((cdfs (D := w.D) depth [] (obsAt w u) M b).run w u).2 ∧
          w.nodeLabel v ∈ ((cdfs (D := w.D) depth [] (obsAt w u) M b).run w u).1.2.2.1) := by
  exact geTwo_cdfs_newNodes_gen w depth [] u M b hb hM hu (by simp)

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
