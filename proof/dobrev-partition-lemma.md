# Dobrev et al., Lemma 5.2: the connected partition of the unexplored nodes

## 0. Status

**Proved, and formalised** in `MobilityMatters/Papers/ConnectedPartition.lean`
(theorem `dobrev_lemma_5_2`; `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`;
no `sorry`, no `native_decide`). The lemma is true as stated in the paper. The proof needs
less than the paper assumes: the connectivity of `G[V_ex]` is not used, and `s = |V_uex|` is
also allowed. This clears the first prerequisite of W5 (`proof/black-hole-map-log-moves.md`);
the protocol itself, its invariant and its cost bound are not addressed here.

## 1. The model and the statement

Source: Dobrev, Flocchini, Prencipe, Santoro, *Searching for a black hole in arbitrary
networks: optimal mobile agents protocols*, Distributed Computing 19 (2006), §5
(local copy `Dobrev2006Searching.pdf`, p. 22–24).

> **Lemma 5.2.** Let `G = (V, E)` be a 2-connected graph and `{V_ex, V_uex}` a partition of
> `V` such that `G_ex` (the graph induced by `V_ex`) is connected. Let `(u, v) ∈ E` with
> `u ∈ V_ex`, `v ∈ V_uex`, and `1 ≤ s < |V_uex|`. Then `V_uex` can be partitioned into `V₁` and
> `V₂` such that `|V₁| = s`, `v ∈ V₁`, and every connected component of `G_a` and `G_b` (the
> graphs induced by `V₁` and `V₂`) is directly reachable from `G_ex`.

"Directly reachable" means: has an edge to a node of `V_ex`. In Algorithm 3
(*CompleteKnowledge*) the lemma is used with `s ≈ |V_uex|/2`, `u` the last safe node of agent
`b` and `v` the node `b` has left `u` towards; the set containing `v` is then given to `b`
(swap the names of `V₁` and `V₂`, i.e. apply the lemma with `s' = |V_uex| − s`).

Lean statement (Mathlib `SimpleGraph`, finite vertex type):

```lean
theorem dobrev_lemma_5_2 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : ∀ c : V, (G.induce ({c}ᶜ : Set V)).Preconnected)      -- no cut node
    (S : Finset V) (_hS : (G.induce (S : Set V)).Connected)      -- not used
    (u v : V) (hu : u ∈ S) (hv : v ∉ S) (huv : G.Adj u v)
    (s : ℕ) (hs1 : 1 ≤ s) (hs : s < Sᶜ.card) :
    ∃ V₁ V₂ : Finset V, Disjoint V₁ V₂ ∧ V₁ ∪ V₂ = Sᶜ ∧ V₁.card = s ∧ v ∈ V₁ ∧
      (∀ C : (G.induce (V₁ : Set V)).ConnectedComponent, ∃ x ∈ C.supp, ∃ z ∈ S, G.Adj x.1 z) ∧
      (∀ C : (G.induce (V₂ : Set V)).ConnectedComponent, ∃ x ∈ C.supp, ∃ z ∈ S, G.Adj x.1 z)
```

Here `S = V_ex`, `Sᶜ = V_uex`. Mathlib has no notion of vertex connectivity; "2-connected" is
rendered as "deleting any one node leaves a preconnected graph", which is implied by the usual
definition (connected, at least 3 nodes, no cut node). The general form
`exists_partition` takes instead the only consequence used (`AvoidReach G S Sᶜ`: every
`b ∈ V_uex \ {c}` has a walk to `S` avoiding `c`, for every `c ∈ V_uex`) and allows
`1 ≤ s ≤ |V_uex|`.

## 2. Literature

| Source | Model / result | Relation to this lemma |
|---|---|---|
| Dobrev et al. 2006, Lemma 5.2 and Algorithm 4 *PartitionC* | Proof via the block tree of `G[V_uex]` and Lemma 5.1 | The statement proved here; the paper's proof needs a block decomposition (not in Mathlib or the repo). |
| Dobrev et al. 2006, Lemma 5.1; Győri 1976, Lovász 1977 | A `k`-connected graph splits into `k` connected parts of prescribed sizes containing prescribed nodes; Lemma 5.1 is the case `k = 2` | Not needed by the proof below. |
| Lempel–Even–Cederbaum st-numbering (`Papers/BlackHoleStNumberingExists.lean`) | st-numbering of a 2-connected `PortGraph` | Would give the lemma per component of `G[V_uex]` after contracting `V_ex` (each such component plus the contracted node is 2-connected), but needs the contraction and a different graph type; not used. |

No novelty is claimed: the extension argument below is elementary, and the lemma is a special
case of known results on connected partitions. No literature search beyond the source and
the two classical references was made, since nothing new is claimed.

## 3. Method

A direct proof by single-node extensions, then a Lean formalisation. The proof avoids blocks,
contractions and st-numberings.

## 4. The result and its proof

Write `U = V \ S`. A set `W ⊆ U` is **good** if every node of `W` has a walk inside `W` to a
node adjacent to `S`; equivalently, every component of `G[W]` has an edge to `S`. A good set
stays good when nodes are added; and if `W` is good and `w` is adjacent to `S ∪ W`, then
`W ∪ {w}` is good.

**Claim (chain).** For every `1 ≤ k ≤ |U|` there is a good `A ⊆ U` with `|A| = k`, `v ∈ A`
and `U \ A` good. Lemma 5.2 is the case `k = s`.

*Base `k = 1`:* `A = {v}` is good since `v` is adjacent to `u ∈ S`. `U \ {v}` is good: a node
`y ∈ U \ {v}` has a walk to `S` in `G − v`; its part before the first node of `S` lies in
`U \ {v}` and ends next to `S`.

*Step.* Let `A` be as claimed with `|A| = k < |U|`, and `Y = U \ A ≠ ∅` (good). It suffices to
find `w ∈ Y` adjacent to `S ∪ A` with `Y \ {w}` good; then `A ∪ {w}` works.

For `c ∈ Y` let `Bad(c)` be the set of nodes of `Y \ {c}` with no walk inside `Y \ {c}` to a
neighbour of `S`. Then `Y \ {c}` is good iff `Bad(c) = ∅`. Two facts about walks:

* (avoid) if `x` reaches `S` inside `W` and `w` does not, then `x` reaches `S` inside `W \ {w}`
  (no node of a walk from `x` to `S` is `w`, since every such node reaches `S`);
* (loop-free) if `x` reaches `S` inside `W` then it does so inside `W \ {x}`.

*Case 1: `Bad(c) = ∅` for every `c ∈ Y`.* Any node of `Y` reaches `S` inside `Y`, so some
`w ∈ Y` is adjacent to `S`; take it.

*Case 2.* Take `c ∈ Y` with `Bad(c) ≠ ∅` and `|Bad(c)|` least.

(a) *Every `w ∈ Bad(c)` has `Bad(w) = ∅`.* We show `Bad(w) ⊆ Bad(c) \ {w}`; minimality
then forces `Bad(w) = ∅`. Let `y ∈ Bad(w)`. If `y = c`: `c` reaches `S` inside `Y \ {c}`
(loop-free), `w` does not, so `c` reaches `S` inside `Y \ {c, w}` (avoid), contradicting
`c ∈ Bad(w)`. If `y ≠ c` and `y` reached `S` inside `Y \ {c}`, then by (avoid) also inside
`Y \ {w}`, a contradiction; so `y ∈ Bad(c)`.

(b) *Some `w ∈ Bad(c)` is adjacent to `A`.* Take `b ∈ Bad(c)` and a walk from `b` to `S` in
`G − c` (2-connectivity). It starts in `Bad(c)` and ends outside it, so it has an edge `qq'`
with `q ∈ Bad(c)`, `q' ∉ Bad(c)`, `q' ≠ c`. If `q' ∈ S`, then `q` reaches `S` trivially; if
`q' ∈ Y \ {c}` then `q'` reaches `S` inside `Y \ {c}` and so does `q`; both contradict
`q ∈ Bad(c)`. Hence `q' ∈ A`, and `w = q` is adjacent to `A` with `Y \ {w}` good by (a). ∎

The connectivity of `G[S]` is never used, and the 2-connectivity is used only as
`AvoidReach`. The partition is constructive (a greedy order `v = w₁, w₂, …, w_|U|` with every
prefix and every suffix good), so the sets for different `s` are nested.

## 5. Computer checks

Lean, `MobilityMatters/Papers/ConnectedPartition.lean` (≈ 300 lines), namespace
`MobilityMatters.Papers.ConnectedPartition`:

| Lean name | content |
|---|---|
| `ReachS`, `Good`, `AvoidReach` | definitions of §4 |
| `ReachS.avoid`, `ReachS.erase_self` | (avoid), (loop-free) |
| `exists_extension` | the step: Cases 1 and 2 |
| `good_erase` | the base: `Sᶜ \ {v}` is good |
| `exists_partition` | the chain, `1 ≤ k ≤ |Sᶜ|`, from `AvoidReach` |
| `components_of_good` | good ⇒ every `ConnectedComponent` of `G.induce A` has an edge to `S` |
| `avoidReach_of_twoConnected` | no cut node ⇒ `AvoidReach` |
| `dobrev_lemma_5_2` | the paper's statement |

`lake build MobilityMatters.Papers.ConnectedPartition`: exit 0 (only the repository-wide
"module system" import warnings). `#print axioms dobrev_lemma_5_2` and `exists_partition`:
`[propext, Classical.choice, Quot.sound]`.

## 6. Caveats

* The hypothesis `hG` ("no single node disconnects `G`") is the Mathlib rendering of
  2-connectivity; it is weaker than the usual definition, so the theorem is at least as strong
  as the paper's. Bridging to the repository's `PortGraph`/`TwoConnected` model (`Adj G`) is not
  done here: the W5 protocol will need a short lemma turning `TwoConnected G` into
  `AvoidReach` for the underlying adjacency, or the Lean statement re-run on
  `SimpleGraph.fromRel (Adj G)`.
* The lemma is existential; the protocol's agents compute the partition locally, so a
  computable version (decidable `ReachS`) may be needed if the algorithm is to be a Lean
  function. The proof is constructive in shape (greedy extensions), but the Lean proof uses
  classical choice.

## 7. What remains for W5

The partition lemma is no longer a blocker. Still open, as listed in
`proof/black-hole-map-log-moves.md`: the reviewed balanced-phase invariant of Algorithm 3
(asynchronous reassignment, notes, the trace of the other agent, safe routes avoiding the
other working set), the O(n) cost per halving phase, the port of the algorithm to the
`GraphInst`/`model_async_map` model, and the lower bound for the `optimal_time` row.
