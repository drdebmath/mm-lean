module

public import MobilityMatters.Survey.TreasureHunt.Labelled.Hunt.Prog

@[expose] public section

/-!
# Treasure hunt with labelled nodes: the explored map and the balls `B_f(G, s)`

Piece of hub task 1872 ([Bouchard2023Almost], §1.2 and §4). The hunter's global variable `M`
(Algorithm 2, line 2) is a `Map`: the label of the source, the known nodes with their degrees, and
the traversed edges as darts `(label of v, port p, label of nbr v p, arrival port rev v p)`.
`Represents w M f` says that `M` is exactly the ball `B_f(G, s)` of the paper (§1.2, PDF p.3: the
edges with an extremity at distance `< f` from `s`, and their extremities; `B_0` is `({s}, ∅)`),
with every edge recorded in both directions. `Map.complete`: every port of every known node is a
recorded edge (no incomplete node; the hunter stops then). The lemmas are the map facts used to
assemble Theorem 5.1.

| source | Lean | status |
|---|---|---|
| edges of `B_f(G, s)` (§1.2) | `InBall`, `BallNode` | DEFINED |
| the map `M` and "`M = B_f(G, s)`" (§4, §5) | `Map`, `dartCode`, `Represents` | DEFINED |
| no incomplete node in `M` | `Map.complete` | DEFINED |
| `M := ({s}, ∅)` (Algorithm 2, line 2) is `B_0(G, s)` | `initMap`, `represents_init` | DEFINED, PROVED |
| nodes at distance `≤ f` are in `B_f` | `ballNode_of_dist_le` | PROVED |
| a complete map contains the component of `s` | `ballNode_of_complete` | PROVED |
| `B_f` is complete once `f ≥ n` | `complete_of_le` | PROVED |
| `e(k)` is monotone, `dist(s, v) ≤ e(dist(s, v))` | `ballEdges_mono`, `dist_le_ballEdges` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo

open MobilityMatters.Assemble.GraphAgents

/-- The port `p` of `v` is (one direction of) an edge of `B_f(G, s)`: a valid port of a node
reachable from `s`, with an extremity at distance `< f` from `s`. -/
def InBall (w : GraphAgentInstance) (f : ℕ) (v : Fin w.n) (p : Fin w.D) : Prop :=
  p.val < w.G.degree v ∧ w.H.Reachable (src w) v ∧
    (w.H.dist (src w) v < f ∨ w.H.dist (src w) (w.G.nbr v p) < f)

/-- The node `v` is a node of `B_f(G, s)`: the source, or an extremity of one of its edges. -/
def BallNode (w : GraphAgentInstance) (f : ℕ) (v : Fin w.n) : Prop :=
  v = src w ∨ ∃ p, InBall w f v p

/-- The record of the port `p` of `v`: label of `v`, `p`, label of the neighbour, arrival port. -/
def dartCode (w : GraphAgentInstance) (v : Fin w.n) (p : Fin w.D) : ℕ × ℕ × ℕ × ℕ :=
  (w.nodeLabel v, p.val, w.nodeLabel (w.G.nbr v p), (w.G.rev v p).val)

/-- The explored map of the hunter: label of the source, known nodes `(label, degree)`, traversed
edges, as darts `(label a, port at a, label b, port at b)`. -/
structure Map where
  /-- label of the source -/
  root : ℕ
  /-- known nodes with their degrees -/
  nodes : List (ℕ × ℕ)
  /-- traversed edges, as darts -/
  edges : List (ℕ × ℕ × ℕ × ℕ)

/-- **`M = B_f(G, s)`**: the map records exactly the nodes of the ball (with their degrees) and
exactly the darts of its edges (both directions; repetitions allowed). -/
structure Represents (w : GraphAgentInstance) (M : Map) (f : ℕ) : Prop where
  root : M.root = w.nodeLabel (src w)
  node_mem : ∀ v, BallNode w f v → (w.nodeLabel v, w.G.degree v) ∈ M.nodes
  mem_node : ∀ x ∈ M.nodes, ∃ v, BallNode w f v ∧ x = (w.nodeLabel v, w.G.degree v)
  dart_mem : ∀ v p, InBall w f v p → dartCode w v p ∈ M.edges
  mem_dart : ∀ e ∈ M.edges, ∃ v p, InBall w f v p ∧ e = dartCode w v p

/-- The map has no incomplete node: every port of every known node is a recorded dart. -/
def Map.complete (M : Map) : Bool :=
  M.nodes.all fun x => (List.range x.2).all fun p => M.edges.any fun e => e.1 == x.1 && e.2.1 == p

/-- The initial map `({s}, ∅)` from the observation at the source. -/
def initMap (o : Obs) : Map := ⟨o.1, [(o.1, o.2.1)], []⟩

/-- `({s}, ∅)` is `B_0(G, s)`. -/
theorem represents_init (w : GraphAgentInstance) : Represents w (initMap (obsAt w (src w))) 0 := by
  have hempty (v : Fin w.n) (p : Fin w.D) (h : InBall w 0 v p) : False := by
    rcases h.2.2 with h | h <;> omega
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases hv with rfl | ⟨p, hp⟩
    · simp [initMap, obsAt]
    · exact (hempty v p hp).elim
  · intro x hx
    exact ⟨src w, Or.inl rfl, by simpa [initMap, obsAt] using hx⟩
  · intro v p hp
    exact (hempty v p hp).elim
  · intro e he
    simp [initMap] at he

/-- If `b` is reachable from `a` and `b ≠ a`, then `b` has a neighbour `c` in `H` that is also reachable from `a` and lies one step closer: `dist(a, c) + 1 = dist(a, b)`. -/
theorem huntMap_predecessor (w : GraphAgentInstance) {a b : Fin w.n}
    (hr : w.H.Reachable a b) (hne : b ≠ a) :
    ∃ c, w.H.Reachable a c ∧ w.H.Adj b c ∧ w.H.dist a c + 1 = w.H.dist a b := by
  obtain ⟨q, hq⟩ := hr.symm.exists_walk_length_eq_dist
  have hdist : w.H.dist b a = w.H.dist a b := SimpleGraph.dist_comm
  rw [hdist] at hq
  cases q with
  | nil => exact (hne rfl).elim
  | cons he q =>
      have hc : w.H.Reachable _ _ := ⟨q⟩
      refine ⟨_, hc.symm, he, ?_⟩
      obtain ⟨r, hrlen⟩ := hc.exists_walk_length_eq_dist
      have hle := w.H.dist_le q
      have hge := w.H.dist_le (SimpleGraph.Walk.cons he r)
      simp only [SimpleGraph.Walk.length] at hq hge
      rw [hdist, hrlen] at hge
      rw [SimpleGraph.dist_comm]
      omega

/-- A node reachable from `s` at distance `≤ f` is a node of `B_f(G, s)`. -/
theorem ballNode_of_dist_le (w : GraphAgentInstance) {f : ℕ} {v : Fin w.n}
    (hr : w.H.Reachable (src w) v) (h : w.H.dist (src w) v ≤ f) : BallNode w f v := by
  by_cases hv : v = src w
  · exact Or.inl hv
  obtain ⟨u, _, ha, hu⟩ := huntMap_predecessor w hr hv
  obtain ⟨p, hp, hpu⟩ := (w.compat v u).1 ha
  refine Or.inr ⟨p, hp, hr, Or.inr ?_⟩
  rw [hpu]
  omega

/-- The ball is closed under reversing a dart: if port `p` of `u` is in `B_f(G, s)`, then the arrival port `rev u p` of the neighbour `nbr u p` is too. -/
theorem huntMap_reverseInBall (w : GraphAgentInstance) {f : ℕ} {u : Fin w.n} {p : Fin w.D}
    (h : InBall w f u p) : InBall w f (w.G.nbr u p) (w.G.rev u p) := by
  obtain ⟨hp, hr, hd⟩ := h
  have ha : w.H.Adj u (w.G.nbr u p) := (w.compat _ _).2 ⟨p, hp, rfl⟩
  refine ⟨w.G.rev_valid u p hp, hr.trans ?_, ?_⟩
  · exact ⟨SimpleGraph.Walk.cons ha SimpleGraph.Walk.nil⟩
  · rw [w.G.rev_spec u p hp]
    exact hd.symm

/-- A complete map that is `B_f(G, s)` contains every node reachable from `s`. -/
theorem ballNode_of_complete (w : GraphAgentInstance) {M : Map} {f : ℕ} {v : Fin w.n}
    (hM : Represents w M f) (hc : M.complete = true) (hr : w.H.Reachable (src w) v) :
    BallNode w f v := by
  unfold Map.complete at hc
  have hstep : ∀ {a b : Fin w.n}, BallNode w f a → w.H.Adj a b → BallNode w f b := by
    intro a b ha hab
    obtain ⟨p, hp, hpb⟩ := (w.compat a b).1 hab
    have hall := List.all_eq_true.mp hc _ (hM.node_mem a ha)
    have hpRange : p.val ∈ List.range (w.G.degree a) := List.mem_range.mpr hp
    have hany : (M.edges.any fun e => e.1 == w.nodeLabel a && e.2.1 == p.val) = true :=
      List.all_eq_true.mp hall _ hpRange
    obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hany
    have hcode : e.1 = w.nodeLabel a ∧ e.2.1 = p.val := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using heq
    obtain ⟨u, q, hq, rfl⟩ := hM.mem_dart e he
    have hua : u = a := w.nodeLabel.injective hcode.1
    have hqp : q = p := Fin.ext hcode.2
    subst u
    subst q
    rw [← hpb]
    exact Or.inr ⟨w.G.rev a p, huntMap_reverseInBall w hq⟩
  have hwalk : ∀ {a b : Fin w.n}, w.H.Walk a b → BallNode w f b → BallNode w f a := by
    intro a b q
    induction q with
    | nil => exact id
    | cons ha _ ih =>
        intro hb
        exact hstep (ih hb) ha.symm
  obtain ⟨q⟩ := hr.symm
  exact hwalk q (Or.inl rfl)

/-- If `b` is reachable from `a` at distance `d` and `k ≤ d`, then some node `c` reachable from `a` is at distance exactly `k`. -/
theorem huntMap_vertexAtDistance (w : GraphAgentInstance) (a : Fin w.n) (k d : ℕ) :
    ∀ b : Fin w.n, w.H.Reachable a b → w.H.dist a b = d → k ≤ d →
      ∃ c : Fin w.n, w.H.Reachable a c ∧ w.H.dist a c = k := by
  induction d with
  | zero =>
      intro b hb hd hk
      exact ⟨b, hb, by omega⟩
  | succ d ih =>
      intro b hb hd hk
      by_cases he : d.succ = k
      · exact ⟨b, hb, hd.trans he⟩
      have hne : b ≠ a := by
        intro hba
        subst b
        simp at hd
      obtain ⟨c, hc, _, hdc⟩ := huntMap_predecessor w hb hne
      exact ih c hc (by omega) (by omega)

/-- A reachable node is at distance `< n` from `a`: the distance `d` gives `d + 1` nodes at pairwise distinct distances `0..d`, so `d + 1 ≤ n`. -/
theorem huntMap_distLtSize (w : GraphAgentInstance) {a b : Fin w.n}
    (hr : w.H.Reachable a b) : w.H.dist a b < w.n := by
  classical
  let d := w.H.dist a b
  have hex : ∀ i : Fin (d + 1), ∃ c : Fin w.n, w.H.dist a c = i.val := by
    intro i
    have hi := i.isLt
    obtain ⟨c, _, hc⟩ := huntMap_vertexAtDistance w a i.val d b hr rfl (by omega)
    exact ⟨c, hc⟩
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro i j hij
    apply Fin.ext
    rw [← hg i, ← hg j, hij]
  have hcard := Fintype.card_le_of_injective g hinj
  simp only [Fintype.card_fin] at hcard
  change w.H.dist a b + 1 ≤ w.n at hcard
  omega

/-- `B_f(G, s)` is complete once `f ≥ n`. -/
theorem complete_of_le (w : GraphAgentInstance) {M : Map} {f : ℕ} (hM : Represents w M f)
    (hf : w.n ≤ f) : M.complete = true := by
  unfold Map.complete
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨u, hu, rfl⟩ := hM.mem_node x hx
  apply List.all_eq_true.mpr
  intro p hp
  have hp' : p < w.G.degree u := List.mem_range.mp hp
  let q : Fin w.D := ⟨p, lt_of_lt_of_le hp' (w.G.degree_le u)⟩
  have hr : w.H.Reachable (src w) u := by
    rcases hu with rfl | ⟨r, hr⟩
    · exact ⟨SimpleGraph.Walk.nil⟩
    · exact hr.2.1
  have hq : InBall w f u q :=
    ⟨hp', hr, Or.inl (lt_of_lt_of_le (huntMap_distLtSize w hr) hf)⟩
  exact List.any_eq_true.mpr ⟨dartCode w u q, hM.dart_mem u q hq, by simp [dartCode, q]⟩

/-- The edge set of `B_k(G, s)`: the edges of `H` with an extremity reachable from `s` at distance `< k`. Its cardinality is `e(k)` (`ballEdges`). -/
def huntMap_edgeBall (w : GraphAgentInstance) (k : ℕ) : Set (Sym2 (Fin w.n)) :=
  {e | e ∈ w.H.edgeSet ∧ ∃ v ∈ e, w.H.Reachable (src w) v ∧ w.H.dist (src w) v < k}

/-- The edge set `huntMap_edgeBall w k` is finite, as a set of edges of a graph on the finite type `Fin n`. -/
theorem huntMap_edgeBallFinite (w : GraphAgentInstance) (k : ℕ) :
    (huntMap_edgeBall w k).Finite := by
  classical
  exact Set.toFinite _

/-- `e(k)` is monotone in `k`. -/
theorem ballEdges_mono (w : GraphAgentInstance) : Monotone (ballEdges w) := by
  intro a b hab
  change (huntMap_edgeBall w a).ncard ≤ (huntMap_edgeBall w b).ncard
  refine Set.ncard_le_ncard ?_ (huntMap_edgeBallFinite w b)
  rintro e ⟨he, u, hu, hr, hd⟩
  exact ⟨he, u, hu, hr, lt_of_lt_of_le hd hab⟩

open Sym2 in
/-- For `v` reachable from `s` and `i < dist(s, v)`, there is an edge in `B_{dist(s, v)}(G, s)` with an extremity at distance exactly `i` from `s` and no extremity at distance `< i`. This gives one distinct edge per level for `dist_le_ballEdges`. -/
theorem huntMap_levelEdge (w : GraphAgentInstance) {v : Fin w.n}
    (hr : w.H.Reachable (src w) v) (i : ℕ) (hi : i < w.H.dist (src w) v) :
    ∃ e : Sym2 (Fin w.n), e ∈ huntMap_edgeBall w (w.H.dist (src w) v) ∧
      (∃ a ∈ e, w.H.dist (src w) a = i) ∧
      (∀ a ∈ e, i ≤ w.H.dist (src w) a) := by
  obtain ⟨b, hb, hbd⟩ := huntMap_vertexAtDistance w (src w) (i + 1)
    (w.H.dist (src w) v) v hr rfl (by omega)
  have hbne : b ≠ src w := by
    intro he
    rw [he] at hbd
    simp at hbd
  obtain ⟨a, ha, hab, had⟩ := huntMap_predecessor w hb hbne
  have hai : w.H.dist (src w) a = i := by omega
  have hmem (x : Fin w.n) : x ∈ s(a, b) ↔ x = a ∨ x = b := Sym2.mem_iff
  have ham : a ∈ s(a, b) := (hmem a).2 (Or.inl rfl)
  have he : s(a, b) ∈ w.H.edgeSet := hab.symm
  refine ⟨s(a, b), ⟨he, a, ham, ha, ?_⟩, ⟨a, ham, hai⟩, ?_⟩
  · omega
  · intro x hx
    rcases (hmem x).1 hx with rfl | rfl <;> omega

/-- A shortest path from `s` to `v` has its `dist(s, v)` edges in `B_{dist(s, v)}(G, s)`. -/
theorem dist_le_ballEdges (w : GraphAgentInstance) {v : Fin w.n} (hr : w.H.Reachable (src w) v) :
    w.H.dist (src w) v ≤ ballEdges w (w.H.dist (src w) v) := by
  classical
  let d := w.H.dist (src w) v
  let S := huntMap_edgeBall w d
  have hex : ∀ i : Fin d, ∃ e : Sym2 (Fin w.n), e ∈ S ∧
      (∃ x ∈ e, w.H.dist (src w) x = i.val) ∧
      (∀ x ∈ e, i.val ≤ w.H.dist (src w) x) :=
    fun i => huntMap_levelEdge w hr i.val i.isLt
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro i j hij
    obtain ⟨a, ha, hda⟩ := (hg i).2.1
    obtain ⟨b, hb, hdb⟩ := (hg j).2.1
    have hji := (hg j).2.2 a (by simpa only [← hij] using ha)
    have hij' := (hg i).2.2 b (by simpa only [hij] using hb)
    apply Fin.ext
    omega
  let e : Fin d ↪ Sym2 (Fin w.n) := ⟨g, hinj⟩
  have hfin : S.Finite := huntMap_edgeBallFinite w d
  have hsubset : Finset.univ.map e ⊆ hfin.toFinset := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp ha
    change g i ∈ hfin.toFinset
    rw [Set.Finite.mem_toFinset]
    exact (hg i).1
  have hcard : S.ncard = hfin.toFinset.card := Set.ncard_eq_toFinset_card S hfin
  change d ≤ S.ncard
  rw [hcard]
  simpa only [Finset.card_map, Finset.card_univ, Fintype.card_fin] using Finset.card_le_card hsubset

end MobilityMatters.Survey.TreasureHunt.LabelledHunt.Algo
