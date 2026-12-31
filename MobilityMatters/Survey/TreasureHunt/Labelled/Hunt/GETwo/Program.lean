module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Trim
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.CdfsBranch
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.RawGeometry
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.RawDarts
public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.GETwo.Facts

@[expose] public section

/-!
# Treasure hunt with labelled nodes: the programs of `GlobalExpansion(l, m)` for `l ≥ 2`

Piece of hub task 1892 ([Bouchard2023Almost], Algorithms 4, 6, 7, 8, PDF p.13-16). Definitions of
`LocalExpansion` (`leLoop`, `leAct`), `Prune` (`pruneAt`, `pruneCut`, `pruneRest`), `Explore`
(`exploreAct`, a DFS traversal of the pruned tree through the sibling `tour`) and
`GlobalExpansion(l, m)` (`geTwoProg`), with the route and CDFS-insertion helpers.
Deviations from the pseudocode, all cost-neutral up to constants:
* `MoveTo(M, u)` follows a shortest recorded route (`geTwo_shortRoute`, iterative deepening over
  `geTwo_findRoute`); line 13 of Algorithm 6 follows the reversed route (same length).
* Explore visits the pruned tree by its DFS traversal (`tour`), also after the bound turns
  negative (no CDFS call then).
* The tree inserted after a CDFS call is the shortest-path tree `exploreNormalize` of its raw darts
  (the raw darts may close cycles, `GETwo/CdfsCycle.lean`); merging (lines 10-12) also normalises.
* GlobalExpansion runs `LocalExpansion` at every node of `B_f` that is incomplete in the start map
  (the incomplete boundary nodes), in the DFS order of the sibling `tour`.
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents
/-- The tree inserted by Explore keeps every discovered label. Its darts
are newly explored real ports, its root distances are bounded by the CDFS
depth, and an incomplete label at nonnegative budget pays for a full branch. -/
theorem geTwo_explore_insertion (w : GraphAgentInstance) (depth : ℕ)
    (u : Fin w.n) (M : Map) (b : ℤ) (hb : 0 ≤ b) (hM : MapSub w M)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes) :
    let R := ((cdfs (D := w.D) depth [] (obsAt w u) M b).run w u).1
    let labels := R.2.2.1.toFinset
    ∃ root : labels, root.val = w.nodeLabel u ∧
      ∃ darts : List (ℕ × ℕ × ℕ × ℕ), darts.Sublist R.2.2.2 ∧
        let T := exploreDartGraph labels darts
        T.IsTree ∧ (∀ v, T.dist root v ≤ depth) ∧
        (∀ e ∈ darts, e ∉ M.edges ∧ e ∈ R.2.1.edges ∧
          e.1 ∈ labels ∧ e.2.2.1 ∈ labels ∧
          ∃ v p, p.val < w.G.degree v ∧ e = dartCode w v p) ∧
        (0 ≤ R.1 → ∀ x : Fin w.n, w.nodeLabel x ∈ labels →
          R.2.1.freePort (w.nodeLabel x) (w.G.degree x) ≠ none →
          depth ≤ Nat.card T.edgeSet) := by
  intro R labels
  have ⟨hconn, hdepth⟩ := cdfs_raw_geometry w depth u M b (by omega) hM hu
  obtain ⟨root, hroot, darts, hdarts, htree, hdist, hcharge⟩ :=
    cdfs_normalized_output w depth u M b (by omega) hM hu hconn
  have hsub := (cdfs_spec w depth b hb u M hM hu).2.2.1
  refine ⟨root, hroot, darts, hdarts, htree,
    fun v => (hdist v).trans_le (hdepth root hroot v), ?_, ?_⟩
  · intro e he
    obtain ⟨hfresh, hmem, hfrom, hto⟩ :=
      cdfs_raw_dart_new w depth u M b (by omega) hM hu e (hdarts.subset he)
    exact ⟨hfresh, hmem, List.mem_toFinset.mpr hfrom, List.mem_toFinset.mpr hto, hsub.dart e hmem⟩
  · intro hbudget x hx hfree
    exact hcharge hbudget x (List.mem_toFinset.mp hx) hfree

/-- A path of valid ports recorded in a map. -/
inductive GeTwoRoute (w : GraphAgentInstance) (M : Map) :
    Fin w.n → Fin w.n → List (ℕ × ℕ × ℕ × ℕ) → Prop
  | nil (u) : GeTwoRoute w M u u []
  | cons {u v : Fin w.n} {p : Fin w.D} {es} (hp : p.val < w.G.degree u)
      (he : dartCode w u p ∈ M.edges) (ht : GeTwoRoute w M (w.G.nbr u p) v es) :
      GeTwoRoute w M u v (dartCode w u p :: es)

/-- Search the known darts for a route of at most the supplied length.
The search uses only the map and the endpoint labels. -/
def geTwo_findRoute (M : Map) (dest : ℕ) :
    ℕ → ℕ → Option (List (ℕ × ℕ × ℕ × ℕ))
  | 0, start => if start = dest then some [] else none
  | fuel + 1, start =>
      if start = dest then some [] else
        M.edges.findSome? fun e =>
          if e.1 = start then (geTwo_findRoute M dest fuel e.2.2.1).map (e :: ·)
          else none

/-- Soundness of `geTwo_findRoute`: if the search on a map `M` with `MapSub w M`, from the label of `u` to the label of `v` with the given fuel, returns `es`, then `es` is a `GeTwoRoute` from `u` to `v` of length at most the fuel. -/
theorem geTwo_findRoute_sound (w : GraphAgentInstance) (M : Map) (hM : MapSub w M)
    (v : Fin w.n) :
    ∀ fuel u es, geTwo_findRoute M (w.nodeLabel v) fuel (w.nodeLabel u) = some es →
      GeTwoRoute w M u v es ∧ es.length ≤ fuel := by
  intro fuel
  induction fuel with
  | zero =>
      intro u es h
      by_cases huv : u = v
      · subst v
        have he : [] = es := by simpa [geTwo_findRoute] using h
        subst es
        exact ⟨.nil _, by simp⟩
      · have hl : w.nodeLabel u ≠ w.nodeLabel v := fun h => huv (w.nodeLabel.injective h)
        simp [geTwo_findRoute, hl] at h
  | succ fuel ih =>
      intro u es h
      by_cases huv : u = v
      · subst v
        have he : [] = es := by simpa [geTwo_findRoute] using h
        subst es
        exact ⟨.nil _, by simp⟩
      · have hl : w.nodeLabel u ≠ w.nodeLabel v := fun h => huv (w.nodeLabel.injective h)
        simp only [geTwo_findRoute, hl, ↓reduceIte] at h
        obtain ⟨e, he, hf⟩ := List.exists_of_findSome?_eq_some h
        split at hf
        next hs =>
          obtain ⟨x, p, hp, rfl⟩ := hM.dart e he
          have hx : x = u := w.nodeLabel.injective hs
          subst x
          change (geTwo_findRoute M (w.nodeLabel v) fuel (w.nodeLabel (w.G.nbr u p))).map _ =
            some es at hf
          cases htail : geTwo_findRoute M (w.nodeLabel v) fuel (w.nodeLabel (w.G.nbr u p)) with
          | none => simp [htail] at hf
          | some ds =>
              have hes : dartCode w u p :: ds = es := by simpa [htail] using hf
              subst es
              obtain ⟨hr, hlen⟩ := ih _ _ htail
              exact ⟨.cons hp he hr, by simpa using Nat.succ_le_succ hlen⟩
        next => simp at hf

/-- Completeness of `geTwo_findRoute`: if a `GeTwoRoute` from `u` to `v` has length at most `fuel`, then the search from the label of `u` to the label of `v` with that fuel returns some route. -/
theorem geTwo_findRoute_complete {w : GraphAgentInstance} {M : Map}
    {u v : Fin w.n} {es : List (ℕ × ℕ × ℕ × ℕ)} (h : GeTwoRoute w M u v es) :
    ∀ fuel, es.length ≤ fuel → ∃ ds, geTwo_findRoute M (w.nodeLabel v) fuel (w.nodeLabel u) =
      some ds := by
  induction h with
  | nil u =>
      intro fuel _
      cases fuel <;> exact ⟨[], by simp [geTwo_findRoute]⟩
  | @cons u v p es hp he ht ih =>
      intro fuel hlen
      cases fuel with
      | zero => simp at hlen
      | succ fuel =>
          by_cases huv : w.nodeLabel u = w.nodeLabel v
          · exact ⟨[], by simp [geTwo_findRoute, huv]⟩
          · obtain ⟨ds, hds⟩ := ih fuel (by simpa using hlen)
            cases hr : geTwo_findRoute M (w.nodeLabel v) (fuel + 1) (w.nodeLabel u) with
            | some ds' => exact ⟨ds', rfl⟩
            | none =>
                simp only [geTwo_findRoute, huv, ↓reduceIte, List.findSome?_eq_none_iff] at hr
                have hbad := hr (dartCode w u p) he
                simp [dartCode, hds] at hbad

/-- Follow the recorded outgoing ports and return the destination observation. -/
def geTwo_followRoute {D : ℕ} : List (ℕ × ℕ × ℕ × ℕ) → Obs → Prog D Obs
  | [], o => .ret o
  | e :: es, o =>
      if hp : e.2.1 < D then .move ⟨e.2.1, hp⟩ (geTwo_followRoute es)
      else .ret o

/-- Specification of `geTwo_followRoute` on a `GeTwoRoute` from `u` to `v`: started at `u` with the observation of `u`, the program ends at `v`, returns the observation of `v`, and makes exactly as many moves as the route has darts. -/
theorem geTwo_followRoute_spec {w : GraphAgentInstance} {M : Map}
    {u v : Fin w.n} {es : List (ℕ × ℕ × ℕ × ℕ)} (h : GeTwoRoute w M u v es) :
    let P := geTwo_followRoute (D := w.D) es (obsAt w u)
    P.endAt w u = v ∧ (P.run w u).1 = obsAt w v ∧ (P.run w u).2.length = es.length := by
  induction h with
  | nil u => simp [geTwo_followRoute, Prog.run, Prog.endAt]
  | @cons u v p es hp he ht ih =>
      have hpD : p.val < w.D := p.isLt
      simpa [geTwo_followRoute, dartCode, hpD, Prog.run, Prog.endAt,
        getLast?_cons_getD] using ih

/-- At the distances allowed by Prune and MoveTo, a CDFS call charges only
edges in the target ball. Both orientations of every charged edge are in it. -/
theorem geTwo_explore_edge_radius (w : GraphAgentInstance) (f l : ℕ) (hl : 2 ≤ l)
    (u x : Fin w.n) (p : Fin w.D)
    (hu : BallNode w (f + l + l / 2 - 1) u) (hx : w.H.Reachable u x)
    (hdepth : w.H.dist u x < l / 2) (hp : p.val < w.G.degree x) :
    InBall w (f + 2 * l - 1) x p ∧
      InBall w (f + 2 * l - 1) (w.G.nbr x p) (w.G.rev x p) := by
  obtain ⟨hs, hd⟩ := trim_ballNode_dist w hu
  have hdist := cdfs_dist_trans w hs hx
  have hball : InBall w (f + 2 * l - 1) x p := ⟨hp, hs.trans hx, Or.inl (by omega)⟩
  exact ⟨hball, huntMap_reverseInBall w hball⟩

/-- Routes concatenate: a route from `u` to `v` followed by a route from `v` to `x` gives a route from `u` to `x` with the appended dart list. -/
theorem GeTwoRoute.append {w : GraphAgentInstance} {M : Map}
    {u v x : Fin w.n} {es ds : List (ℕ × ℕ × ℕ × ℕ)}
    (h : GeTwoRoute w M u v es) (ht : GeTwoRoute w M v x ds) :
    GeTwoRoute w M u x (es ++ ds) := by
  induction h with
  | nil => exact ht
  | cons hp he _ ih => exact .cons hp he (ih ht)

/-- The ports that retrace a recorded route, from its endpoint to its start. -/
def geTwo_returnRoute (es : List (ℕ × ℕ × ℕ × ℕ)) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  es.reverse.map fun e => (e.2.2.1, e.2.2.2, e.1, e.2.1)

/-- For a map with `MapSub w M`, the reversed route `geTwo_returnRoute es` of a `GeTwoRoute` from `u` to `v` is a `GeTwoRoute` from `v` back to `u`. -/
theorem geTwo_returnRoute_spec {w : GraphAgentInstance} {M : Map} (hM : MapSub w M)
    {u v : Fin w.n} {es : List (ℕ × ℕ × ℕ × ℕ)} (h : GeTwoRoute w M u v es) :
    GeTwoRoute w M v u (geTwo_returnRoute es) := by
  induction h with
  | nil u => exact .nil u
  | @cons u v p es hp he ht ih =>
      have hq := w.G.rev_valid u p hp
      have hb := hM.symm u p he
      have hback : GeTwoRoute w M (w.G.nbr u p)
          (w.G.nbr (w.G.nbr u p) (w.G.rev u p))
          [dartCode w (w.G.nbr u p) (w.G.rev u p)] := .cons hq hb (.nil _)
      rw [w.G.rev_spec u p hp] at hback
      have heq :
          ((dartCode w u p).2.2.1, (dartCode w u p).2.2.2,
            (dartCode w u p).1, (dartCode w u p).2.1) =
            dartCode w (w.G.nbr u p) (w.G.rev u p) := by
        simp [dartCode, w.G.rev_spec u p hp, cdfs_rev_rev w hp]
      simpa only [geTwo_returnRoute, List.reverse_cons, List.map_append, List.map_cons,
        List.map_nil, heq] using ih.append hback

/-- A positive-depth Explore call from an incomplete node spends at least
one unit of budget. This also holds for the call that makes the budget negative. -/
theorem geTwo_explore_decrease (w : GraphAgentInstance) (u : Fin w.n) (M : Map)
    (depth : ℕ) (b : ℤ) (hdepth : 1 ≤ depth) (hb : 0 ≤ b) (hM : MapSub w M)
    (hu : (w.nodeLabel u, w.G.degree u) ∈ M.nodes)
    (hfree : M.freePort (w.nodeLabel u) (w.G.degree u) ≠ none) :
    ((cdfs (D := w.D) depth [] (obsAt w u) M b).run w u).1.1 < b := by
  cases hp : M.freePort (w.nodeLabel u) (w.G.degree u) with
  | none => exact (hfree hp).elim
  | some p =>
      have hvisit := geTwo_cdfs_start_visited w u M depth b hdepth hb hM hu p hp
      have hpos := List.length_pos_of_mem hvisit
      obtain ⟨hRun, _⟩ := cdfs_gen w depth [] u M b (by omega) hM hu
      obtain ⟨E, _, _, hlen, hbudget⟩ := hRun.expl
      omega

/-- The two map invariants needed for the visit clause of Lemma 5.3. -/
theorem geTwo_visits_of_contains (w : GraphAgentInstance) (M N : Map) (f k : ℕ)
    (hM : Represents w M f) (hN : MapContains w N k) (trace : List (Fin w.n))
    (hnodes : ∀ v, (w.nodeLabel v, w.G.degree v) ∈ N.nodes →
      (w.nodeLabel v, w.G.degree v) ∈ M.nodes ∨ v ∈ trace) :
    ∀ v, BallNode w k v → BallNode w f v ∨ v ∈ trace := by
  intro v hv
  rcases hnodes v (hN.node v hv) with hm | htrace
  · obtain ⟨x, hx, heq⟩ := hM.mem_node _ hm
    have hvx : v = x := w.nodeLabel.injective (congrArg Prod.fst heq)
    exact Or.inl (hvx.symm ▸ hx)
  · exact Or.inr htrace

/-- Charge red and blue traversals to the pruned trees, with a constant charge
per iteration for rounding. A singleton at the LocalExpansion start has zero
red traversals. The remaining record, if any, is the budget-exhausting iteration. -/
theorem geTwo_charge_navigation (l H : ℕ) (completed : List (ℕ × ℕ))
    (last : Option (ℕ × ℕ))
    (hcount : (completed ++ last.toList).length ≤ H)
    (hcompleted : (completed.map Prod.snd).sum ≤ H)
    (hlast : ∀ s ∈ last.toList, s.2 ≤ H)
    (hroute : ∀ s ∈ completed ++ last.toList,
      s.1 ≤ l ∧ (s.1 = 0 ∨ l / 8 ≤ s.2)) :
    ((completed ++ last.toList).map fun s => s.1 + 2 * s.2).sum ≤ 27 * H := by
  have hsum (L : List (ℕ × ℕ))
      (h : ∀ s ∈ L, s.1 ≤ l ∧ (s.1 = 0 ∨ l / 8 ≤ s.2)) :
      (L.map fun s => s.1 + 2 * s.2).sum ≤ 10 * (L.map Prod.snd).sum + 7 * L.length := by
    induction L with
    | nil => simp
    | cons s L ih =>
        obtain ⟨hlen, hsize⟩ := h s (by simp)
        have ht := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rcases hsize with hzero | hlarge <;> omega
  have hedges : ((completed ++ last.toList).map Prod.snd).sum ≤ 2 * H := by
    cases last with
    | none => simpa using hcompleted.trans (by omega : H ≤ 2 * H)
    | some s =>
        have hs := hlast s (by simp)
        simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
          List.sum_append, List.sum_cons, List.sum_nil, add_zero]
        omega
  have htotal := hsum _ hroute
  omega


/-! ## Map queries and shortest routes -/

/-- The degree the map records for the label `x` (`0` if `x` is not a node of the map). -/
def Map.degOf (M : Map) (x : ℕ) : ℕ :=
  ((M.nodes.find? fun y => y.1 == x).map Prod.snd).getD 0

/-- The node labelled `x` is incomplete in `M` (it has a free port). -/
def Map.incompleteAt (M : Map) (x : ℕ) : Bool := (M.freePort x (M.degOf x)).isSome

/-- `MoveTo(M, dest)`: a shortest recorded route of length at most `l` from `start`
(the first fuel `n ≤ l` at which `geTwo_findRoute` succeeds). -/
def geTwo_shortRoute (M : Map) (dest l start : ℕ) : Option (List (ℕ × ℕ × ℕ × ℕ)) :=
  (List.range (l + 1)).findSome? fun n => geTwo_findRoute M dest n start

/-! ## Trees: darts in both orientations, tree distances, subtrees -/

/-- The darts of a tree in both orientations. -/
def trDarts (T : Tr) : List (ℕ × ℕ × ℕ × ℕ) :=
  T.2 ++ T.2.map fun e => (e.2.2.1, e.2.2.2, e.1, e.2.1)

/-- The tree as a map rooted at `r` (the input of the DFS traversal `tour`). -/
def trMap (T : Tr) (r : ℕ) : Map := ⟨r, T.1.map fun x => (x, 0), trDarts T⟩

/-- The labels within `n` tree edges of `a`. -/
def trBall (T : Tr) (a : ℕ) : ℕ → List ℕ
  | 0 => [a]
  | n + 1 =>
      let B := trBall T a n
      B ++ ((trDarts T).filter fun e => B.contains e.1).map fun e => e.2.2.1

/-- The tree distance from `a` to `x` (`|T.1| + 1` if `x` is not reached). -/
def trDist (T : Tr) (a x : ℕ) : ℕ :=
  ((List.range (T.1.length + 1)).find? fun n => (trBall T a n).contains x).getD (T.1.length + 1)

/-- The eccentricity of `u` in `T`. -/
def trEcc (T : Tr) (u : ℕ) : ℕ := (T.1.map (trDist T u)).foldr max 0

/-- The subgraph of `T` induced by the labels `S`. -/
def trRestrict (T : Tr) (S : List ℕ) : Tr :=
  (T.1.filter (S.contains ·), T.2.filter fun e => S.contains e.1 && S.contains e.2.2.1)

/-- The labels of the subtree of `T`, rooted at `v`, hanging at `u`. -/
def trSubtree (T : Tr) (v u : ℕ) : List ℕ :=
  T.1.filter fun x => trDist T v x == trDist T v u + trDist T u x

/-! ## Prune (Algorithm 7) -/

/-- The depth `max{1, ⌊l/4⌋}` of the cut (line 5 of Algorithm 7). -/
def pruneDepth (l : ℕ) : ℕ := max 1 (l / 4)

/-- The subtrees cut from `T` rooted at `v` (lines 5-8 of Algorithm 7). -/
def pruneCut (l : ℕ) (T : Tr) (v : ℕ) : List Tr :=
  ((T.1.dedup.filter fun u => trDist T v u == pruneDepth l).filter fun u =>
      l / 4 - 1 ≤ trEcc (trRestrict T (trSubtree T v u)) u).map fun u =>
    trRestrict T (trSubtree T v u)

/-- What remains of `T` after the cuts (line 9 of Algorithm 7). -/
def pruneRest (l : ℕ) (T : Tr) (v : ℕ) : Tr :=
  trRestrict T (T.1.filter fun x => !((pruneCut l T v).any fun P => P.1.contains x))

/-- **Prune(l)** at the node labelled `u`: the new tree set and the pruned tree `T_u'`. -/
def pruneAt (l : ℕ) (Ts : List Tr) (u : ℕ) : List Tr × Tr :=
  match Ts.find? (fun T => T.1.contains u) with
  | none => (Ts, ([u], []))
  | some T => (Ts.erase T ++ pruneCut l T u ++ [pruneRest l T u], pruneRest l T u)

/-! ## Merging and removal (lines 9-12 of Algorithm 6) -/

/-- The BFS spanning tree of `T ⊔ T'` from its smallest label. -/
def trUnion (T T' : Tr) : Tr :=
  let labels := T.1 ++ T'.1
  (labels, exploreNormalize labels (T.2 ++ T'.2) (labels.min?.getD 0) labels.length)

/-- Merge the first tree with a later tree sharing a node, if any. -/
def trMergeStep : List Tr → List Tr
  | [] => []
  | T :: Ts =>
      match Ts.find? (fun T' => T.1.any (T'.1.contains ·)) with
      | none => T :: trMergeStep Ts
      | some T' => trUnion T T' :: Ts.erase T'

/-- Lines 10-12 of Algorithm 6: merge until the trees are node-disjoint. -/
def trMerge (Ts : List Tr) : List Tr := (trMergeStep)^[Ts.length] Ts

/-- Line 9 of Algorithm 6: keep the trees with an incomplete node. -/
def trKeepIncomplete (M : Map) (Ts : List Tr) : List Tr :=
  Ts.filter fun T => T.1.any M.incompleteAt

/-! ## Explore (Algorithm 8) -/

/-- The state of LocalExpansion: the bound, the map and the tree set `T`. -/
abbrev LEState : Type := ℤ × Map × List Tr

/-- Line 6-8 of Algorithm 8 at the node observed as `o`: if it is incomplete, run
`CDFS(⌊l/2⌋, bound)` and add its (normalised) tree to `T`. -/
def exploreAct {D : ℕ} (l : ℕ) (s : LEState) (o : Obs) : Prog D LEState :=
  if s.2.1.freePort o.1 o.2.1 = none then .ret s else
  Prog.bind (cdfs (D := D) (l / 2) [] o s.2.1 s.1) fun r =>
    .ret (r.1, r.2.1, s.2.2 ++ [(r.2.2.1, exploreNormalize r.2.2.1 r.2.2.2 o.1 (l / 2))])

/-- Stop once the bound is negative. -/
def exploreStop (s : LEState) : Bool := decide (s.1 < 0)

/-- **Explore(l, bound)** from the node observed as `o`, over the pruned tree `T`. -/
def exploreProg {D : ℕ} (l : ℕ) (T : Tr) (o : Obs) (s : LEState) : Prog D LEState :=
  tour (exploreAct l) exploreStop (trMap T o.1) o s

/-! ## LocalExpansion (Algorithm 6) and GlobalExpansion (Algorithm 4) -/

/-- Line 5 of Algorithm 6: a shortest route from `v` to the smallest incomplete tree node within
map distance `l`. -/
def leTarget (l : ℕ) (M : Map) (Ts : List Tr) (v : ℕ) : Option (List (ℕ × ℕ × ℕ × ℕ)) :=
  match ((Ts.flatMap (·.1)).filter fun x =>
      M.incompleteAt x && (geTwo_shortRoute M x l v).isSome).min? with
  | none => none
  | some u => geTwo_shortRoute M u l v

/-- The while loop of Algorithm 6 from the node observed as `o`, on fuel `k`. -/
def leLoop {D : ℕ} (l : ℕ) : ℕ → Obs → LEState → Prog D LEState
  | 0, _, s => .ret s
  | k + 1, o, s =>
      if s.1 < 0 then .ret s else
      match leTarget l s.2.1 s.2.2 o.1 with
      | none => .ret s
      | some route =>
          Prog.bind (geTwo_followRoute route o) fun ou =>
            let P := pruneAt l s.2.2 ou.1
            Prog.bind (exploreProg l P.2 ou (s.1, s.2.1, P.1)) fun s' =>
              Prog.bind (geTwo_followRoute (geTwo_returnRoute route) ou) fun _ =>
                leLoop l k o (s'.1, s'.2.1, trMerge (trKeepIncomplete s'.2.1 s'.2.2))

/-- **LocalExpansion(l, bound)** at the node observed as `o`, run when that node is incomplete in
the start map `M0` (lines 2-3 of Algorithm 6, then the loop on fuel `bound + 1`). -/
def leAct {D : ℕ} (l : ℕ) (M0 : Map) (s : LEState) (o : Obs) : Prog D LEState :=
  if M0.freePort o.1 o.2.1 = none then .ret s else
  let Ts := if s.2.1.freePort o.1 o.2.1 ≠ none ∧ ¬ (s.2.2.any fun T => T.1.contains o.1) then
    s.2.2 ++ [([o.1], [])] else s.2.2
  leLoop l (s.1.toNat + 1) o (s.1, s.2.1, Ts)

/-- **GlobalExpansion(l, m)** for `l ≥ 2`, `m ≠ ⊥` (Algorithm 4) from the source observed as `o`
with the map `M = B_f(G, s)`: the DFS traversal of `M`, LocalExpansion at its incomplete nodes,
stopping once the bound is negative; returns `(bound ≥ 0, map)`. -/
def geTwoProg (D : ℕ) (o : Obs) (l m0 : ℕ) (M : Map) : Prog D (Bool × Map) :=
  Prog.bind (tour (leAct l M) exploreStop M o ((m0 : ℤ), M, [])) fun s =>
    .ret (decide (0 ≤ s.1), s.2.1)

/-- The cost constant of `geTwoProg`. -/
def geTwoC : ℕ := 400

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
