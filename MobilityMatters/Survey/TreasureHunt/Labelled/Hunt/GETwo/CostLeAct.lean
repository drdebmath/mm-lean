module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostRoute
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostExplore
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostPrune
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostMerge
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CostRetire
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.StructTourRun

@[expose] public section

/-!
# Treasure hunt with labelled nodes: `GlobalExpansion(l, m)` for `l ≥ 2`: amortised cost of LocalExpansion (Claims 5.5-5.7)

Piece of hub task 2411 (`geTwo_cost`, [Bouchard2023Almost] Lemma 5.3 for `l ≥ 2`, `m ≠ ⊥`,
Claims 5.3, 5.5-5.7, PDF p.13-16 and p.19-24), about the program `geTwoProg` of `GETwo/Program.lean`.

| source | Lean | status |
|---|---|---|
| amortised cost of LocalExpansion (Claims 5.5-5.7) | `geTwo_leAct_potential` | PROVED |

The table records the initial stub status. `geTwo_leAct_potential` is now **PROVED** for the
LocalExpansion program described in `GETwo/Program.lean`. Each continuing iteration
charges its moves to the pruned tree's retired darts and the budget it spends. The reserve
covers the iteration that makes the budget negative.
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- A tree `T` is known from the map `N` on the instance `w` when `T` is good (`TrGood T`), every dart in `T.2` occurs in `N.edges`, and every label `x` in `T.1` is the node label of some node `v : Fin w.n` whose pair `(w.nodeLabel v, w.G.degree v)` is recorded in `N.nodes`. -/

def leCostKnown (w : GraphAgentInstance) (N : Map) (T : Tr) : Prop :=
  TrGood T ∧ (∀ e ∈ T.2, e ∈ N.edges) ∧
    (∀ x ∈ T.1, ∃ v : Fin w.n, (w.nodeLabel v, w.G.degree v) ∈ N.nodes ∧
      x = w.nodeLabel v)

/-- The cost invariant for an `LEState` `s` with treasure `f` and threshold `l`: either the budget `s.1` is negative, or `0 ≤ s.1`, the map `s.2.1` is a submap of `w` and contains `f`, and every tree `T` in `s.2.2` is known from `s.2.1` and is either big for `l` (`TrBig l T`) or has every label in `T.1` allowed by `allow` and some label in `T.1` incomplete in `s.2.1`. -/

def leCostOK (w : GraphAgentInstance) (f l : ℕ) (allow : ℕ → Prop)
    (s : LEState) : Prop :=
  s.1 < 0 ∨ 0 ≤ s.1 ∧ MapSub w s.2.1 ∧ MapContains w s.2.1 f ∧
    ∀ T ∈ s.2.2, leCostKnown w s.2.1 T ∧
      (TrBig l T ∨ (∀ x ∈ T.1, allow x) ∧ T.1.any s.2.1.incompleteAt = true)

/-- The program `P` pays for its run from state `s`, starting at `v`, when it ends at `v`, its final state is `leCostOK` with no label allowed (`fun _ => False`), and the run length plus the potential `geTwoPot m0` of the final state does not exceed the potential of `s`. -/

def leCostPays (w : GraphAgentInstance) (f l m0 : ℕ) (v : Fin w.n)
    (s : LEState) (P : Prog w.D LEState) : Prop :=
  P.endAt w v = v ∧ leCostOK w f l (fun _ => False) (P.run w v).1 ∧
    ((P.run w v).2.length : ℤ) + geTwoPot m0 (P.run w v).1 ≤ geTwoPot m0 s

/-- If `N` is a submap of `w` and the pair `(w.nodeLabel v, w.G.degree v)` is recorded in `N.nodes`, then `N.degOf (w.nodeLabel v)` recovers the actual degree `w.G.degree v`. -/

private theorem leCostDegree (w : GraphAgentInstance) (N : Map) (hN : MapSub w N)
    (v : Fin w.n) (hv : (w.nodeLabel v, w.G.degree v) ∈ N.nodes) :
    N.degOf (w.nodeLabel v) = w.G.degree v := by
  unfold Map.degOf
  cases h : N.nodes.find? (fun y => y.1 == w.nodeLabel v) with
  | none =>
    have hc := List.find?_eq_none.mp h _ hv
    simp at hc
  | some y =>
    have hy : y.1 = w.nodeLabel v := by simpa using List.find?_some h
    obtain ⟨u, hu⟩ := hN.node y (List.mem_of_find?_eq_some h)
    have huv : u = v := w.nodeLabel.injective (by simpa [hu] using hy)
    subst u
    simp [hu]

/-- The short route in `N` from a label `a` to itself, for any threshold `l`, is the empty route `some []`. -/

private theorem leCostSelfRoute (N : Map) (a l : ℕ) :
    geTwo_shortRoute N a l a = some [] := by
  have h : ∀ n, geTwo_findRoute N a n a = some [] := by
    intro n
    cases n <;> simp [geTwo_findRoute]
  have hz : 0 ∈ List.range (l + 1) := List.mem_range.mpr (Nat.zero_lt_succ l)
  unfold geTwo_shortRoute
  cases he : List.range (l + 1) with
  | nil => simp [he] at hz
  | cons n ns => simp [List.findSome?, h]

/-- If `leTarget l N Ts a` selects the route `some es`, then some label `x` occurring in some tree of `Ts` is incomplete in `N` and its short route to `a` is exactly `es`. -/

private theorem leCostTargetSome (l : ℕ) (N : Map) (Ts : List Tr) (a : ℕ)
    (es : List (ℕ × ℕ × ℕ × ℕ)) (h : leTarget l N Ts a = some es) :
    ∃ x, (∃ T ∈ Ts, x ∈ T.1) ∧ N.incompleteAt x = true ∧
      geTwo_shortRoute N x l a = some es := by
  unfold leTarget at h
  split at h
  · simp at h
  · rename_i x hx
    obtain ⟨hm, hi⟩ := List.mem_filter.mp (List.min?_mem hx)
    have hi' : N.incompleteAt x = true ∧ (geTwo_shortRoute N x l a).isSome = true := by
      simpa only [Bool.and_eq_true] using hi
    exact ⟨x, List.mem_flatMap.mp hm, hi'.1, h⟩

/-- If `leTarget l N Ts a` finds no target and some tree `T` in `Ts` contains `a`, then `a` is not incomplete in `N`: the empty self-route would otherwise have made `a` a target. -/

private theorem leCostNoSelf (l : ℕ) (N : Map) (Ts : List Tr) (a : ℕ)
    (h : leTarget l N Ts a = none) (T : Tr) (hT : T ∈ Ts) (ha : a ∈ T.1) :
    N.incompleteAt a ≠ true := by
  intro hi
  have hm : a ∈ (Ts.flatMap (·.1)).filter
      (fun x => N.incompleteAt x && (geTwo_shortRoute N x l a).isSome) :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨T, hT, ha⟩,
      by simp [hi, leCostSelfRoute]⟩
  unfold leTarget at h
  split at h
  · rename_i he
    rw [List.min?_eq_none_iff.mp he] at hm
    simp at hm
  · rename_i x hx
    have hs : N.incompleteAt x = true ∧ (geTwo_shortRoute N x l a).isSome = true := by
      simpa only [Bool.and_eq_true] using (List.mem_filter.mp (List.min?_mem hx)).2
    simpa [h] using hs.2

/-- Knownness is monotone in the map: if every edge of `N` is an edge of `N'` and every node entry of `N` is a node entry of `N'`, then `leCostKnown w N T` implies `leCostKnown w N' T`. -/

private theorem leCostKnownMono (w : GraphAgentInstance) {N N' : Map} {T : Tr}
    (he : ∀ e ∈ N.edges, e ∈ N'.edges) (hn : ∀ x ∈ N.nodes, x ∈ N'.nodes)
    (hT : leCostKnown w N T) : leCostKnown w N' T := by
  refine ⟨hT.1, fun e h => he e (hT.2.1 e h), ?_⟩
  intro x hx
  obtain ⟨v, hv, h⟩ := hT.2.2 x hx
  exact ⟨v, hn _ hv, h⟩

/-- Pruning the trees `Ts` at the label `x`, under the assumption that `x` occurs in some tree of `Ts` and every tree is known from `N` and is either big for `l` or consists only of the label `a`, yields a decomposition `P.1 = L ++ [P.2]` of `pruneAt l Ts x` whose leftover trees `L` keep the same known/big-or-only-`a` property, whose pruned tree `P.2` is known from `N`, contains `x`, and is big for `l` or has `x = a`, with total size `tsSize L + trSize P.2 ≤ tsSize Ts`. -/

private theorem leCostPruned (w : GraphAgentInstance) (N : Map) (l a x : ℕ) (Ts : List Tr)
    (hx : ∃ T ∈ Ts, x ∈ T.1)
    (hTs : ∀ T ∈ Ts, leCostKnown w N T ∧ (TrBig l T ∨ ∀ y ∈ T.1, y = a)) :
    let P := pruneAt l Ts x
    ∃ L : List Tr, P.1 = L ++ [P.2] ∧
      (∀ T ∈ L, leCostKnown w N T ∧ (TrBig l T ∨ ∀ y ∈ T.1, y = a)) ∧
      leCostKnown w N P.2 ∧ x ∈ P.2.1 ∧ (TrBig l P.2 ∨ x = a) ∧
      tsSize L + trSize P.2 ≤ tsSize Ts := by
  dsimp only
  cases hfind : Ts.find? (fun T => T.1.contains x) with
  | none =>
    obtain ⟨T, hT, hxT⟩ := hx
    have hh := List.find?_eq_none.mp hfind T hT
    simp [hxT] at hh
  | some T =>
    simp only [pruneAt, hfind]
    have hT := List.mem_of_find?_eq_some hfind
    have hxT : x ∈ T.1 := by simpa using List.find?_some hfind
    obtain ⟨hknown, hshape⟩ := hTs T hT
    obtain ⟨hgood, hxP, hbig, hcut, hsize, hEd, hEc, hXd, hXc⟩ :=
      geTwo_prune_spec l T x hknown.1 hxT
    refine ⟨Ts.erase T ++ pruneCut l T x, by simp [List.append_assoc], ?_,
      ⟨hgood, fun e he => hknown.2.1 e (hEd e he),
        fun y hy => hknown.2.2 y (hXd y hy)⟩, hxP, ?_, ?_⟩
    · intro A hA
      rcases List.mem_append.mp hA with he | hc
      · exact hTs A (List.mem_of_mem_erase he)
      · exact ⟨⟨(hcut A hc).1, fun e he => hknown.2.1 e (hEc A hc e he),
          fun y hy => hknown.2.2 y (hXc A hc y hy)⟩, Or.inl (hcut A hc).2⟩
    · rcases hshape with h | h
      · exact Or.inl (hbig h)
      · exact Or.inr (h x hxT)
    · have hp := (List.perm_cons_erase hT).map trSize
      have hs : tsSize Ts = trSize T + tsSize (Ts.erase T) := by
        unfold tsSize
        rw [hp.sum_eq]
        rfl
      rw [retire_tsSize_append]
      omega

/-- Filtering `Ts` to the trees with an incomplete label in `N` (`trKeepIncomplete N Ts`) does not increase the total size `tsSize`. -/

private theorem leCostFilterSize (N : Map) (Ts : List Tr) :
    tsSize (trKeepIncomplete N Ts) ≤ tsSize Ts := by
  unfold trKeepIncomplete
  induction Ts with
  | nil => simp [tsSize]
  | cons T Ts ih =>
    cases h : T.1.any N.incompleteAt <;>
      simp [h, tsSize] at ih ⊢ <;> omega

/-- Merging the incomplete trees of `Ts` in `N` (`trMerge (trKeepIncomplete N Ts)`), when every tree of `Ts` is known from `N` and every kept tree is big for `l` or consists only of the label `a`, gives trees that are known from `N` and are either big for `l` or consist only of `a` and have an incomplete label; the merged total size does not exceed the kept total size. -/

private theorem leCostMerged (w : GraphAgentInstance) (N : Map) (l a : ℕ) (Ts : List Tr)
    (hknown : ∀ T ∈ Ts, leCostKnown w N T)
    (hshape : ∀ T ∈ trKeepIncomplete N Ts, TrBig l T ∨ ∀ x ∈ T.1, x = a) :
    (∀ T ∈ trMerge (trKeepIncomplete N Ts), leCostKnown w N T ∧
      (TrBig l T ∨ (∀ x ∈ T.1, x = a) ∧ T.1.any N.incompleteAt = true)) ∧
    tsSize (trMerge (trKeepIncomplete N Ts)) ≤ tsSize (trKeepIncomplete N Ts) := by
  obtain ⟨hmerge, hsize, hedges⟩ := geTwo_merge_spec N Ts (fun T hT => (hknown T hT).1)
  refine ⟨?_, hsize⟩
  intro T hT
  obtain ⟨hg, hi, S, _, hS, hlabels⟩ := hmerge T hT
  have hsource (x : ℕ) : x ∈ T.1 ↔ ∃ A ∈ S, x ∈ A.1 := by
    calc
      x ∈ T.1 ↔ x ∈ T.1.toFinset := List.mem_toFinset.symm
      _ ↔ x ∈ (S.flatMap (·.1)).toFinset := by rw [hlabels]
      _ ↔ _ := by simp only [List.mem_toFinset, List.mem_flatMap]
  refine ⟨⟨hg, ?_, ?_⟩, ?_⟩
  · intro e he
    obtain ⟨A, hA, heA⟩ := hedges T hT e he
    exact (hknown A hA).2.1 e heA
  · intro x hx
    obtain ⟨A, hA, hxA⟩ := (hsource x).mp hx
    have hmem := (List.mem_filter.mp (hS A hA)).1
    exact (hknown A hmem).2.2 x hxA
  · by_cases hb : ∃ A ∈ S, TrBig l A
    · obtain ⟨A, hA, hbA⟩ := hb
      left
      have hsub : A.1.toFinset ⊆ T.1.toFinset := by
        intro x hx
        exact List.mem_toFinset.mpr ((hsource x).mpr ⟨A, hA, List.mem_toFinset.mp hx⟩)
      exact le_trans hbA (Finset.card_le_card hsub)
    · refine Or.inr ⟨?_, hi⟩
      intro x hx
      obtain ⟨A, hA, hxA⟩ := (hsource x).mp hx
      exact ((hshape A (hS A hA)).resolve_left (fun h => hb ⟨A, hA, h⟩)) x hxA

/-- One LocalExpansion step from a state `s` with nonnegative budget, a submap containing `f`, and trees known from `s.2.1` and big for `l` or consisting only of `w.nodeLabel v`: if `leTarget` selects the route `es` from `w.nodeLabel v`, there is a node `u` reached from `v` by a route of `es` in `s.2.1`, such that exploring the tree pruned at `w.nodeLabel u` returns to `u`, strictly decreases the budget, restores `leCostOK` with only `w.nodeLabel v` allowed, and satisfies `2 * es.length + R.2.length + geTwoPot m0 s' ≤ geTwoPot m0 s` for the resulting state `s'`. Requires `2 ≤ l`. -/

private theorem leCostStep (w : GraphAgentInstance) (f l m0 : ℕ) (hl : 2 ≤ l)
    (v : Fin w.n) (s : LEState) (es : List (ℕ × ℕ × ℕ × ℕ))
    (hb : 0 ≤ s.1) (hM : MapSub w s.2.1) (hC : MapContains w s.2.1 f)
    (hTs : ∀ T ∈ s.2.2, leCostKnown w s.2.1 T ∧
      (TrBig l T ∨ ∀ x ∈ T.1, x = w.nodeLabel v))
    (ht : leTarget l s.2.1 s.2.2 (w.nodeLabel v) = some es) :
    ∃ u : Fin w.n, GeTwoRoute w s.2.1 v u es ∧
      let P := pruneAt l s.2.2 (w.nodeLabel u)
      let E := exploreProg (D := w.D) l P.2 (obsAt w u) (s.1, s.2.1, P.1)
      let R := E.run w u
      let s' : LEState := (R.1.1, R.1.2.1, trMerge (trKeepIncomplete R.1.2.1 R.1.2.2))
      E.endAt w u = u ∧ s'.1 < s.1 ∧ leCostOK w f l (· = w.nodeLabel v) s' ∧
        2 * (es.length : ℤ) + (R.2.length : ℤ) + geTwoPot m0 s' ≤ geTwoPot m0 s := by
  obtain ⟨x, hx, hi, hshort⟩ := leCostTargetSome l s.2.1 s.2.2 (w.nodeLabel v) es ht
  obtain ⟨T, hT, hxT⟩ := hx
  obtain ⟨u, hu, hxu⟩ := (hTs T hT).1.2.2 x hxT
  subst x
  obtain ⟨k, _, hk⟩ := List.exists_of_findSome?_eq_some hshort
  refine ⟨u, (geTwo_findRoute_sound w s.2.1 hM u k v es hk).1, ?_⟩
  let P := pruneAt l s.2.2 (w.nodeLabel u)
  let I : LEState := (s.1, s.2.1, P.1)
  let E := exploreProg (D := w.D) l P.2 (obsAt w u) I
  let R := E.run w u
  let N := R.1.2.1
  let s' : LEState := (R.1.1, N, trMerge (trKeepIncomplete N R.1.2.2))
  change E.endAt w u = u ∧ s'.1 < s.1 ∧ leCostOK w f l (· = w.nodeLabel v) s' ∧
    2 * (es.length : ℤ) + (R.2.length : ℤ) + geTwoPot m0 s' ≤ geTwoPot m0 s
  obtain ⟨L, hL, hLknown, hP, huP, hPbig, hPsize⟩ :=
    leCostPruned w s.2.1 l (w.nodeLabel v) (w.nodeLabel u) s.2.2 ⟨T, hT, hxT⟩ hTs
  have hf : s.2.1.freePort (w.nodeLabel u) (w.G.degree u) ≠ none := by
    simpa only [Map.incompleteAt, leCostDegree w s.2.1 hM u hu, Option.isSome_iff_ne_none]
      using hi
  have hI : -1 ≤ I.1 := by change -1 ≤ s.1; omega
  obtain ⟨hend, hN, hedges, hnodes, hdecr, hcomplete, new, hnew, hnsize, hnewKnown⟩ :=
    geTwo_exploreProg_spec w l hl P.2 hP.1 u huP I hI hM hP.2.1 hP.2.2
  have hdec : R.1.1 < s.1 := hdecr hb hf
  obtain ⟨hlow, _, hcost⟩ := geTwo_exploreProg_cost w l P.2 (obsAt w u) I u hI
  change -1 ≤ R.1.1 at hlow
  change (R.2.length : ℤ) ≤ 4 * (trSize P.2 : ℤ) + 2 * (s.1 - R.1.1) at hcost
  change (tsSize new : ℤ) ≤ s.1 - R.1.1 at hnsize
  have hrNat : es.length ≤ 8 * trSize P.2 + 7 := by
    rcases hPbig with hbig | he
    · have hc := trGood_card_le P.2 hP.1
      have hr := geTwo_leTarget_length l s.2.1 s.2.2 (w.nodeLabel v) es ht
      have hcard : l / 8 + 1 ≤ P.2.1.toFinset.card := hbig
      have hdiv : l / 8 ≤ trSize P.2 := by omega
      have hrem := Nat.mod_lt l (by decide : 0 < 8)
      have hdecomp := Nat.mod_add_div l 8
      omega
    · have hz : geTwo_shortRoute s.2.1 (w.nodeLabel u) l (w.nodeLabel v) = some [] := by
        rw [he]
        exact leCostSelfRoute _ _ _
      rw [Option.some.inj (hshort.symm.trans hz)]
      simp
  have hr : (es.length : ℤ) ≤ 8 * (trSize P.2 : ℤ) + 7 := by exact_mod_cast hrNat
  have hPsizeZ : (tsSize L : ℤ) + (trSize P.2 : ℤ) ≤ (tsSize s.2.2 : ℤ) := by
    exact_mod_cast hPsize
  refine ⟨hend, hdec, ?_⟩
  by_cases hneg : R.1.1 < 0
  · have hneg' : s'.1 < 0 := hneg
    refine ⟨Or.inl hneg', ?_⟩
    simp only [geTwoPot, ite_eq_left hneg', ite_eq_right (not_lt.mpr hb)]
    omega
  · have hb' : 0 ≤ R.1.1 := by omega
    have hb'' : 0 ≤ s'.1 := hb'
    have hPN : leCostKnown w N P.2 := leCostKnownMono w hedges hnodes hP
    have hretired : P.2.1.any N.incompleteAt = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨x, hx, hi'⟩ := List.any_eq_true.mp h
      obtain ⟨z, hz, rfl⟩ := hPN.2.2 x hx
      have hfree : N.freePort (w.nodeLabel z) (w.G.degree z) ≠ none := by
        simpa only [Map.incompleteAt, leCostDegree w N hN z hz, Option.isSome_iff_ne_none]
          using hi'
      exact hfree (hcomplete hb' z hx)
    have hraw : R.1.2.2 = L ++ ([P.2] ++ new) := by
      change R.1.2.2 = P.1 ++ new at hnew
      rw [hnew, show P.1 = L ++ [P.2] from hL, List.append_assoc]
    have hkept : trKeepIncomplete N R.1.2.2 =
        trKeepIncomplete N L ++ trKeepIncomplete N new := by
      rw [hraw]
      simp [trKeepIncomplete, List.filter_append, hretired]
    have hrawKnown : ∀ A ∈ R.1.2.2, leCostKnown w N A := by
      intro A hA
      rw [hraw] at hA
      simp only [List.mem_append, List.mem_singleton] at hA
      rcases hA with hA | rfl | hA
      · exact leCostKnownMono w hedges hnodes (hLknown A hA).1
      · exact hPN
      · obtain ⟨hg, he, hn, _⟩ := hnewKnown A hA
        exact ⟨hg, he, hn⟩
    have hshape : ∀ A ∈ trKeepIncomplete N R.1.2.2,
        TrBig l A ∨ ∀ x ∈ A.1, x = w.nodeLabel v := by
      intro A hA
      rw [hkept] at hA
      rcases List.mem_append.mp hA with hA | hA
      · exact (hLknown A (List.mem_filter.mp hA).1).2
      · obtain ⟨hm, hi'⟩ := List.mem_filter.mp hA
        obtain ⟨x, hx, hix⟩ := List.any_eq_true.mp hi'
        obtain ⟨_, _, hn, hbig⟩ := hnewKnown A hm
        obtain ⟨z, hz, rfl⟩ := hn x hx
        have hfree : N.freePort (w.nodeLabel z) (w.G.degree z) ≠ none := by
          simpa only [Map.incompleteAt, leCostDegree w N hN z hz, Option.isSome_iff_ne_none]
            using hix
        exact Or.inl (hbig hb' ⟨z, hx, hfree⟩)
    obtain ⟨hfinal, hsize⟩ :=
      leCostMerged w N l (w.nodeLabel v) R.1.2.2 hrawKnown hshape
    have hsize' : tsSize s'.2.2 ≤ tsSize L + tsSize new := by
      calc
        tsSize s'.2.2 ≤ tsSize (trKeepIncomplete N R.1.2.2) := hsize
        _ = tsSize (trKeepIncomplete N L) + tsSize (trKeepIncomplete N new) := by
          rw [hkept, retire_tsSize_append]
        _ ≤ tsSize L + tsSize new :=
          Nat.add_le_add (leCostFilterSize N L) (leCostFilterSize N new)
    have hsizeZ : (tsSize s'.2.2 : ℤ) ≤ (tsSize L : ℤ) + (tsSize new : ℤ) := by
      exact_mod_cast hsize'
    have hC' : MapContains w N f :=
      ⟨fun x hx => hnodes _ (hC.node x hx), fun x p hp => hedges _ (hC.dart x p hp)⟩
    refine ⟨Or.inr ⟨hb'', hN, hC', hfinal⟩, ?_⟩
    simp only [geTwoPot, ite_eq_right (not_lt.mpr hb), ite_eq_right (not_lt.mpr hb'')]
    change 2 * (es.length : ℤ) + (R.2.length : ℤ) +
        (40 * R.1.1 + 20 * (tsSize s'.2.2 : ℤ) + 100 * ((m0 : ℤ) + 1)) ≤
      40 * s.1 + 20 * (tsSize s.2.2 : ℤ) + 100 * ((m0 : ℤ) + 1)
    omega

private theorem leCostBindState (w : GraphAgentInstance) {α β : Type}
    (P : Prog w.D α) (Q : α → Prog w.D β) (v : Fin w.n) :
    ((Prog.bind P Q).run w v).1 = ((Q (P.run w v).1).run w (P.endAt w v)).1 := by
  rw [Prog.run_bind]

private theorem leCostBindLength (w : GraphAgentInstance) {α β : Type}
    (P : Prog w.D α) (Q : α → Prog w.D β) (v : Fin w.n) :
    ((Prog.bind P Q).run w v).2.length =
      (P.run w v).2.length + ((Q (P.run w v).1).run w (P.endAt w v)).2.length := by
  rw [Prog.run_bind, List.length_append]

private theorem leCostRet (w : GraphAgentInstance) (f l m0 : ℕ) (v : Fin w.n)
    (s : LEState) (hs : leCostOK w f l (fun _ => False) s) :
    leCostPays w f l m0 v s (Prog.ret s) := by
  simp [leCostPays, Prog.endAt, Prog.run, hs]

private theorem leCostLoop (w : GraphAgentInstance) (f l m0 : ℕ) (hl : 2 ≤ l)
    (v : Fin w.n) :
    ∀ (k : ℕ) (s : LEState), leCostOK w f l (· = w.nodeLabel v) s →
      (0 ≤ s.1 → s.1.toNat < k) →
      leCostPays w f l m0 v s (leLoop (D := w.D) l k (obsAt w v) s) := by
  intro k
  induction k with
  | zero =>
    intro s _ hf
    have hneg : s.1 < 0 := by
      by_contra! h
      have := hf h
      omega
    simpa only [leLoop] using leCostRet w f l m0 v s (Or.inl hneg)
  | succ k ih =>
    intro s hs hf
    by_cases hn : s.1 < 0
    · simpa only [leLoop, hn, ↓reduceIte] using leCostRet w f l m0 v s (Or.inl hn)
    obtain ⟨hb, hM, hC, hTs⟩ := hs.resolve_left hn
    have ho : (obsAt w v).1 = w.nodeLabel v := rfl
    cases ht : leTarget l s.2.1 s.2.2 (w.nodeLabel v) with
    | none =>
      have hdone : leCostOK w f l (fun _ => False) s := by
        refine Or.inr ⟨hb, hM, hC, ?_⟩
        intro T hT
        obtain ⟨hg, hbig | ⟨he, hi⟩⟩ := hTs T hT
        · exact ⟨hg, Or.inl hbig⟩
        · obtain ⟨x, hx, hix⟩ := List.any_eq_true.mp hi
          have hxv := he x hx
          rw [hxv] at hx hix
          exact (leCostNoSelf l s.2.1 s.2.2 (w.nodeLabel v) ht T hT hx hix).elim
      simpa only [leLoop, hn, ↓reduceIte, ho, ht] using leCostRet w f l m0 v s hdone
    | some es =>
      have hshape : ∀ T ∈ s.2.2, leCostKnown w s.2.1 T ∧
          (TrBig l T ∨ ∀ x ∈ T.1, x = w.nodeLabel v) :=
        fun T hT => ⟨(hTs T hT).1, (hTs T hT).2.imp id And.left⟩
      obtain ⟨u, hr, hstep⟩ := leCostStep w f l m0 hl v s es hb hM hC hshape ht
      dsimp only at hstep
      obtain ⟨hE, hdec, hOK, hpay⟩ := hstep
      obtain ⟨hout, hobs, houtLen⟩ := geTwo_followRoute_spec hr
      obtain ⟨hback, _, hbackLen⟩ := geTwo_followRoute_spec (geTwo_returnRoute_spec hM hr)
      rw [geTwo_returnRoute_length] at hbackLen
      let P := pruneAt l s.2.2 (w.nodeLabel u)
      let E := exploreProg (D := w.D) l P.2 (obsAt w u) (s.1, s.2.1, P.1)
      let R := E.run w u
      let s' : LEState := (R.1.1, R.1.2.1, trMerge (trKeepIncomplete R.1.2.1 R.1.2.2))
      have hf' : 0 ≤ s'.1 → s'.1.toNat < k := by
        intro hp
        have hd : s'.1 < s.1 := hdec
        have hh := hf hb
        omega
      obtain ⟨hend, hinv, hcost⟩ := ih s' hOK hf'
      have hou : (obsAt w u).1 = w.nodeLabel u := rfl
      simp only [leCostPays, leLoop, hn, ↓reduceIte, ho, ht, geTwo_endAt_bind, leCostBindState,
        leCostBindLength, hout, hobs, hou, hE, hback, houtLen, hbackLen]
      refine ⟨hend, hinv, ?_⟩
      change ((es.length + (R.2.length +
        (es.length + ((leLoop (D := w.D) l k (obsAt w v) s').run w v).2.length)) : ℕ) : ℤ) +
        geTwoPot m0 ((leLoop (D := w.D) l k (obsAt w v) s').run w v).1 ≤ geTwoPot m0 s
      change 2 * (es.length : ℤ) + (R.2.length : ℤ) + geTwoPot m0 s' ≤ geTwoPot m0 s at hpay
      push_cast
      omega

private theorem leCostSingleton (a : ℕ) : TrGood ([a], []) := by
  have ha : a ∈ ([a] : List ℕ).toFinset := by simp
  let r : ([a] : List ℕ).toFinset := ⟨a, ha⟩
  have he (x : ([a] : List ℕ).toFinset) : x = r :=
    Subtype.ext (by simpa [r] using x.property)
  have : Nonempty (([a] : List ℕ).toFinset) := ⟨r⟩
  have hc : (exploreDartGraph ([a] : List ℕ).toFinset []).Connected := by
    refine ⟨fun x y => ?_⟩
    rw [he x, he y]
  have hn : exploreNormalize [a] [] a ([a] : List ℕ).length = [] := by
    have h := (exploreNormalize_sublist [a] [] a ([a] : List ℕ).length).length_le
    simpa using h
  exact ⟨by simp, by simpa only [hn] using exploreNormalize_isTree [a] [] a ha hc⟩

/-- **The amortised cost of LocalExpansion** (Claims 5.5-5.7): there is an invariant of the state,
holding at the start of GlobalExpansion, under which `leAct` at a node of `B_f` returns to it, keeps
the invariant, and pays its moves out of the potential `geTwoPot m0`. Per completed iteration the two
routes (`≤ l ≤ 8 |T_u'| + 7`, or `0` at the start singleton) and the tour of `T_u'` (`≤ 4 |T_u'|`)
are paid by the retired darts of `T_u'` and the spent bound (`≥ 1`); the last iteration is paid by
the reserve. -/
theorem geTwo_leAct_potential (w : GraphAgentInstance) (f l m0 : ℕ) (M : Map)
    (hM : Represents w M f) (hl : 2 ≤ l) (hm : 1 ≤ m0) :
    ∃ Inv : LEState → Prop, Inv ((m0 : ℤ), M, []) ∧
      ∀ s v, Inv s → exploreStop s = false → BallNode w f v →
        (leAct (D := w.D) l M s (obsAt w v)).endAt w v = v ∧
        Inv ((leAct (D := w.D) l M s (obsAt w v)).run w v).1 ∧
        (((leAct (D := w.D) l M s (obsAt w v)).run w v).2.length : ℤ) +
          geTwoPot m0 ((leAct (D := w.D) l M s (obsAt w v)).run w v).1 ≤ geTwoPot m0 s := by
  refine ⟨leCostOK w f l (fun _ => False), ?_, ?_⟩
  · obtain ⟨hsub, hcontains⟩ := mapSub_of_represents w M f hM
    exact Or.inr ⟨by omega, hsub, hcontains, by simp⟩
  · intro s v hs hstop hv
    change leCostPays w f l m0 v s (leAct (D := w.D) l M s (obsAt w v))
    have hneg : ¬ s.1 < 0 := by simpa [exploreStop] using hstop
    obtain ⟨hb, hsub, hC, hTs⟩ := hs.resolve_left hneg
    unfold leAct
    split
    · exact leCostRet w f l m0 v s hs
    · let Ts := if s.2.1.freePort (w.nodeLabel v) (w.G.degree v) ≠ none ∧
          ¬ (s.2.2.any fun T => T.1.contains (w.nodeLabel v)) then
          s.2.2 ++ [([w.nodeLabel v], [])] else s.2.2
      let s' : LEState := (s.1, s.2.1, Ts)
      change leCostPays w f l m0 v s
        (leLoop (D := w.D) l (s.1.toNat + 1) (obsAt w v) s')
      have hs' : leCostOK w f l (· = w.nodeLabel v) s' := by
        refine Or.inr ⟨hb, hsub, hC, ?_⟩
        have hold (T : Tr) (hT : T ∈ s.2.2) :
            leCostKnown w s.2.1 T ∧ (TrBig l T ∨
              (∀ x ∈ T.1, x = w.nodeLabel v) ∧ T.1.any s.2.1.incompleteAt = true) := by
          obtain ⟨hk, hbig | ⟨he, hi⟩⟩ := hTs T hT
          · exact ⟨hk, Or.inl hbig⟩
          · exact ⟨hk, Or.inr ⟨fun x hx => (he x hx).elim, hi⟩⟩
        change ∀ T ∈ Ts, leCostKnown w s.2.1 T ∧ (TrBig l T ∨
          (∀ x ∈ T.1, x = w.nodeLabel v) ∧ T.1.any s.2.1.incompleteAt = true)
        dsimp only [Ts]
        split
        · rename_i hadd
          intro T hT
          rcases List.mem_append.mp hT with hT | hT
          · exact hold T hT
          · simp only [List.mem_singleton] at hT
            subst T
            have hknown := hC.node v hv
            have hi : s.2.1.incompleteAt (w.nodeLabel v) = true := by
              simpa only [Map.incompleteAt, leCostDegree w s.2.1 hsub v hknown,
                Option.isSome_iff_ne_none] using hadd.1
            refine ⟨⟨leCostSingleton _, by simp, ?_⟩, Or.inr ⟨?_, ?_⟩⟩
            · intro x hx
              exact ⟨v, hknown, by simpa using hx⟩
            · intro x hx
              simpa using hx
            · simp [hi]
        · exact hold
      have hsize : tsSize Ts = tsSize s.2.2 := by
        dsimp only [Ts]
        split <;> simp [tsSize, trSize, List.map_append, List.sum_append]
      have hpot : geTwoPot m0 s' = geTwoPot m0 s := by
        simp only [geTwoPot, s', hsize]
      simpa only [leCostPays, hpot] using
        leCostLoop w f l m0 hl v (s.1.toNat + 1) s' hs' (fun _ => Nat.lt_succ_self _)

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
