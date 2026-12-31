module

public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.SeparatorCombine

@[expose] public section

/-!
# The invariant step (hub task 1864)

Part of the existence half of Fürer and Raghavachari, "Approximating the minimum-degree Steiner tree to within one of optimal" (J. Algorithms 17, 1994), Theorem 2.2 / Section 3, used for `exists_blocking_tree` (SeparatorTree.lean) and the lower bound of [Czyzowicz2017Collisionfree, Theorem 3.4] (variant `map-graphs`).

| statement | Lean | status |
|---|---|---|
| unmarking the marked nodes of an S-free path keeps the invariant | `flex_step` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.Separator

/-- The start node `u` of any `T`-walk `p : T.Walk u v` lies in its support. -/
private theorem separatorStep_startSupport {V : Type*} {T : SimpleGraph V}
    {u v : V} (p : T.Walk u v) : u ∈ p.support := by
  cases p <;> simp [SimpleGraph.Walk.support]

/-- The end node `v` of any `T`-walk `p : T.Walk u v` lies in its support. -/
private theorem separatorStep_endSupport {V : Type*} {T : SimpleGraph V}
    {u v : V} (p : T.Walk u v) : v ∈ p.support := by
  induction p with
  | nil => simp [SimpleGraph.Walk.support]
  | cons _ _ ih => simp [SimpleGraph.Walk.support, ih]

/-- If an edge `s(x, c)` occurs among the edges of a walk `p`, then its endpoint `c` lies in the support of `p`. -/
private theorem separatorStep_edgeSupport {V : Type*} (T : SimpleGraph V)
    {u v : V} (p : T.Walk u v) {x c : V} :
    s(x, c) ∈ p.edges → c ∈ p.support := by
  induction p with
  | nil =>
    intro he
    change s(x, c) ∈ ([] : List (Sym2 V)) at he
    simp at he
  | @cons a b d hab q ih =>
    intro he
    change s(x, c) ∈ s(a, b) :: q.edges at he
    change c ∈ a :: q.support
    rcases List.mem_cons.mp he with he | he
    · rw [Sym2.eq_iff] at he
      rcases he with ⟨_, hc⟩ | ⟨_, hc⟩
      · subst c
        exact List.mem_cons.mpr (Or.inr (separatorStep_startSupport q))
      · exact List.mem_cons.mpr (Or.inl hc)
    · exact List.mem_cons.mpr (Or.inr (ih he))

/-- If no node of the walk `p` from `u` to `v` lies in `W`, then every node `y` of its support is reachable from `u` in `offW T W`, the forest `T` with the nodes of `W` removed. -/
private theorem separatorStep_reachSupport {V : Type*} (T : SimpleGraph V) (W : Finset V)
    {u v : V} (p : T.Walk u v) :
    (∀ z ∈ p.support, z ∉ W) → ∀ y ∈ p.support, (offW T W).Reachable u y := by
  induction p with
  | nil =>
    intro _ y hy
    simp [SimpleGraph.Walk.support] at hy
    subst y
    exact SimpleGraph.Reachable.refl _
  | @cons a b d hab q ih =>
    intro h y hy
    have ha : a ∉ W := h a (by simp [SimpleGraph.Walk.support])
    have htail : ∀ z ∈ q.support, z ∉ W := by
      intro z hz
      apply h z
      change z ∈ a :: q.support
      exact List.mem_cons.mpr (Or.inr hz)
    have hb : b ∉ W := htail b (separatorStep_startSupport q)
    change y ∈ a :: q.support at hy
    rcases List.mem_cons.mp hy with hya | hy
    · subst y
      exact SimpleGraph.Reachable.refl _
    · have hab' := (offW_adj T W a b).2 ⟨hab, ha, hb⟩
      exact hab'.reachable.trans (ih htail y hy)

/-- Any two nodes of the component `compOf T W x` of `T - W` are reachable from each other inside the subgraph `inside T (compOf T W x)`, i.e. using only nodes of that component. -/
private theorem separatorStep_insideComponent {V : Type*} (T : SimpleGraph V)
    (W : Finset V) (x : V) :
    ∀ y ∈ compOf T W x, ∀ z ∈ compOf T W x,
      (inside T (compOf T W x)).Reachable y z := by
  intro y hy z hz
  have hyz : (offW T W).Reachable y z :=
    (show (offW T W).Reachable x y from hy).symm.trans
      (show (offW T W).Reachable x z from hz)
  obtain ⟨p⟩ := hyz
  clear hz
  revert hy
  induction p with
  | nil =>
    intro _
    exact SimpleGraph.Reachable.refl _
  | @cons a b d hab q ih =>
    intro ha
    have hb : b ∈ compOf T W x :=
      (show (offW T W).Reachable x a from ha).trans hab.reachable
    have hab' : (inside T (compOf T W x)).Adj a b :=
      (fc_inside_adj T (compOf T W x) a b).2 ⟨((offW_adj T W a b).1 hab).1, ha, hb⟩
    exact hab'.reachable.trans (ih hb)

open Classical in
/-- **The invariant step** (Fürer-Raghavachari 1994, Section 3).  `k` bounds the degrees of `T`,
`W` contains every node of degree `k` and only nodes of degree `≥ k - 1`, and `Flex` holds.  If an
edge `uv` of `G` joins two components of `T - W` and the `T`-path from `u` to `v` has no node of
degree `k`, unmarking the nodes of `W` on that path keeps `Flex`. -/
theorem flex_step {V : Type*} [Fintype V] (G T : SimpleGraph V) (hTG : T ≤ G) (hT : T.IsTree)
    (k : ℕ) (hdeg : ∀ v, T.degree v ≤ k) (W : Finset V)
    (hWS : ∀ v, T.degree v = k → v ∈ W) (hWB : ∀ w ∈ W, k ≤ T.degree w + 1)
    (hflex : Flex G T k W) (u v : V) (huv : G.Adj u v) (hu : u ∉ W) (hv : v ∉ W)
    (hsep : ¬ (offW T W).Reachable u v)
    (hpath : ∀ p : T.Walk u v, p.IsPath → ∀ y ∈ p.support, T.degree y < k) :
    Flex G T k (W.filter (fun w => ¬ ∃ p : T.Walk u v, p.IsPath ∧ w ∈ p.support)) := by
  let W' := W.filter (fun w => ¬ ∃ p : T.Walk u v, p.IsPath ∧ w ∈ p.support)
  change Flex G T k W'
  have hsubW : W' ⊆ W := by
    intro y hy
    exact (Finset.mem_filter.mp hy).1
  have hremoved (y : V) (hy : y ∈ W) (hy' : y ∉ W') :
      ∃ p : T.Walk u v, p.IsPath ∧ y ∈ p.support := by
    by_contra h
    exact hy' (Finset.mem_filter.mpr ⟨hy, h⟩)
  have hsmall (y : V) (hy : y ∉ W') : T.degree y + 1 ≤ k := by
    by_cases hyW : y ∈ W
    · obtain ⟨p, hp, hyp⟩ := hremoved y hyW hy
      have hlt := hpath p hp y hyp
      omega
    · have hle := hdeg y
      have hne : T.degree y ≠ k := fun he => hyW (hWS y he)
      omega
  have hcomp (a : V) : compOf T W a ⊆ compOf T W' a := by
    intro b hb
    refine fc_lift_reach (offW T W) (offW T W') ?_ hb
    intro y z hyz
    obtain ⟨h, hy, hz⟩ := (offW_adj T W y z).1 hyz
    exact ((offW_adj T W' y z).2
      ⟨h, fun hy' => hy (hsubW hy'), fun hz' => hz (hsubW hz')⟩).reachable
  intro x hx
  by_cases hxW : x ∈ W
  · obtain ⟨p, hp, hxp⟩ := hremoved x hxW hx
    have havoid : ∀ y ∈ p.support, y ∉ W' := by
      intro y hy hyW'
      exact (Finset.mem_filter.mp hyW').2 ⟨p, hp, hy⟩
    have hr := separatorStep_reachSupport T W' p havoid
    have hrx := hr x hxp
    have huK : u ∈ compOf T W' x := hrx.symm
    have hvK : v ∈ compOf T W' x := hrx.symm.trans (hr v (separatorStep_endSupport p))
    have hxK : x ∈ compOf T W' x := SimpleGraph.Reachable.refl _
    have hxv : x ≠ v := fun h => hv (h ▸ hxW)
    obtain ⟨c, hxc, he⟩ := exists_adj_mem_edges_of_mem_support T p hxp hxv
    have hcK : c ∈ compOf T W' x :=
      hrx.symm.trans (hr c (separatorStep_edgeSupport T p (x := x) he))
    have hsub : compOf T W u ∪ compOf T W v ∪ {x, c} ⊆ compOf T W' x := by
      intro y hy
      rcases hy with hy | hy
      · rcases hy with hy | hy
        · exact (show (offW T W').Reachable x u from huK).trans
            (show (offW T W').Reachable u y from hcomp u hy)
        · exact (show (offW T W').Reachable x v from hvK).trans
            (show (offW T W').Reachable v y from hcomp v hy)
      · rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
        rcases hy with rfl | rfl
        · exact hxK
        · exact hcK
    have hacyclic : T.IsAcyclic := by
      first | exact hT.isAcyclic | exact hT.2
    have hcut := not_reachable_deleteEdge_of_mem_edges T hacyclic p hp s(x, c) he
    obtain ⟨T', hT'G, hT't, hAg, hD, hxD, hOther, hC⟩ :=
      flex_combine G T hTG hT k W hflex u v x c huv hu hv hsep hxW hxc hcut
    refine ⟨T', hT'G, hT't, ?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact hAg a b (fun h => hab ⟨hsub h.1, hsub h.2⟩)
    · intro y hy
      by_cases hyOld : y ∈ compOf T W u ∪ compOf T W v
      · exact hD y hyOld
      · have hyLe := hOther y hyOld
        have hyBound := hsmall y (fc_not_mem_W T W' hx hy)
        omega
    · have hxDegree : T.degree x + 1 = k := Nat.le_antisymm (hsmall x hx) (hWB x hxW)
      omega
    · exact hC _ hsub (separatorStep_insideComponent T W' x)
  · obtain ⟨T', hT'G, hT't, hAg, hD, hxD, hC⟩ := hflex x hxW
    have hsub := hcomp x
    refine ⟨T', hT'G, hT't, ?_, ?_, hxD, ?_⟩
    · intro a b hab
      exact hAg a b (fun h => hab ⟨hsub h.1, hsub h.2⟩)
    · intro y hy
      by_cases hyOld : y ∈ compOf T W x
      · exact hD y hyOld
      · have hEq : T'.degree y = T.degree y :=
          fc_degree_congr T' T (fun z => hAg y z (fun h => hyOld h.1))
        rw [hEq]
        exact hsmall y (fc_not_mem_W T W' hx hy)
    · intro y hy z hz
      refine fc_lift_reach _ _ ?_ (separatorStep_insideComponent T W' x y hy z hz)
      intro a b hab
      obtain ⟨habT, ha, hb⟩ := (fc_inside_adj T (compOf T W' x) a b).1 hab
      by_cases habOld : a ∈ compOf T W x ∧ b ∈ compOf T W x
      · refine fc_lift_reach _ _ ?_ (hC a habOld.1 b habOld.2)
        intro c d hcd
        obtain ⟨hcdT', hc, hd⟩ := (fc_inside_adj T' (compOf T W x) c d).1 hcd
        exact ((fc_inside_adj T' (compOf T W' x) c d).2
          ⟨hcdT', hsub hc, hsub hd⟩).reachable
      · exact ((fc_inside_adj T' (compOf T W' x) a b).2
          ⟨(hAg a b habOld).2 habT, ha, hb⟩).reachable

end MobilityMatters.Survey.CollisionFreeExploration.Separator
