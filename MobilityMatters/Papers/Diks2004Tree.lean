module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic

@[expose] public section

set_option linter.style.haveILetI false

/-!
# Tree exploration with little memory (Diks, Fraigniaud, Kranakis, Pelc)

Krzysztof Diks, Pierre Fraigniaud, Evangelos Kranakis, Andrzej Pelc,
*Tree Exploration with Little Memory*, SODA 2002, pp. 588–597; Journal of Algorithms
51(1):38–63, 2004.  The PDF of the paper is
`MobilityMatters/papers/Diks2004Tree.pdf`.

This file formalises the model of the paper and the proofs of the results whose proof the
paper gives as an argument:

* **Proposition 2.1** (p. 590): a robot that explores all the trees of maximum degree `A`
  must have at least `A` states, that is `⌈log A⌉` bits of memory.  **Audit (22 Oct 2026):**
  the Lean version (`proposition2_1_vacuous`) is VACUOUS, see below;
* **Algorithm CHOOSE-NEXT** and **Proposition 2.2** (p. 590): the robot leaves the
  starting node by the port `1` and, after entering a node of degree `d` by the port `i`,
  leaves it by the port `(i mod d) + 1`; it uses `1 + (A+1)²` states, that is
  `O(log A)` bits, and it traverses every edge of the tree;
* **Theorem 4.1** (p. 593): a robot that explores with return a tree of `n` nodes must have
  at least `n` states, that is `⌈log n⌉` bits of memory.

**Audit notes (22 Oct 2026; `verify/papers-audit.md`).**  The model is faithful.
* `proposition2_1` and `proposition2_1_bits` were renamed `proposition2_1_vacuous` and
  `proposition2_1_bits_vacuous`.  Their hypothesis `hex` asks the robot to *explore with stop*
  every tree of degree `≤ A`; by the paper's own Theorem 3.1 no robot does this for `A ≥ 3`,
  and for `A ≤ 2` the conclusion is only `A ≤ |S|`.  The paper's Proposition 2.1 is about
  *perpetual* exploration (`lb_Diks2004Tree_trees_perpetual_0`); the fix (not done here) is to
  assume `TraversesAllEdges` instead, since the proof only uses crossings of the centre's
  ports.
* Theorem 4.1 (`theorem4_1`) is genuinely proved and matches the paper; non-vacuity is not
  witnessed in Lean (STACK-OF-PORTS is not formalised).  It is stated for `PortTree`, not for
  any port-labelled graph as an earlier docstring said.
* Proposition 2.2 is proved as a state count only.

The two lower bounds are the results the survey records for this paper
(`lb_Diks2004Tree_trees_perpetual_0`, `lb_Diks2004Tree_trees_return_0`); the algorithm is
the survey's `obligation_Diks2004Tree_trees_perpetual_0`.

## The model

The model is the model of Section 2 of the paper.

* **Trees with locally labelled ports** (`PortTree`).  A tree is undirected, its nodes are
  unlabelled, and the edges incident to a node `v` carry *distinct local* port numbers.
  The paper numbers the ports of a node of degree `d` by `1, …, d`; here they are numbered
  `0, …, d - 1`, as everywhere else in this library, and the paper's rule is therefore
  translated as "after entering a node of degree `d` by the port `i`, leave it by the port
  `(i + 1) mod d`".  There is **no coherence** between the two ends of an edge beyond the
  pairing of the ports (`inv`): the port `p` at `v` leads to the node `w` and to the port
  `q` at `w`, and the port `q` at `w` leads back to `v` and to the port `p` at `v`.
* **The tree property.**  The paper restricts attention to trees, because the presence of a
  cycle makes exploration with stop impossible.  The tree property is recorded here in the
  form the proofs use: the tree is **rooted** at the node the robot starts from, every node
  but the root has a parent, the parent edge is an edge of the tree, every edge is a parent
  edge, and the depth decreases by one along a parent edge (`parent`, `depth`,
  `parent_edge`).  The instances of the model are therefore the trees together with their
  start node; quantifying over the instances quantifies over all start nodes, as the
  paper's tasks require.
* **The robot** (`Robot`).  A robot with `k`-bit memory is a deterministic state machine
  with `K = 2^k` states, an initial state, and a set of final states.  In a non-final state
  `S` the state determines a local port number `i_S` and the robot leaves the node by that
  port; upon traversing the edge it reads the port number at the node it enters and the
  degree of that node, and this pair of integers is the input symbol that causes the
  transition from `S` to `S'`.  The robot continues moving until it enters a final state
  for the first time; then it stops.
* **The three tasks** (Section 2 of the paper).
  * *perpetual exploration*: the robot has to traverse all the edges of the tree but is not
    required to stop (`PerpetualExploration`);
  * *exploration with stop*: starting at any node, the robot has to traverse all the edges
    and stop at some node (`ExploresWithStop`);
  * *exploration with return*: starting at any node, the robot has to traverse all the
    edges and stop at the **starting** node (`ExploresWithReturn`).

## The proof, in outline

1. **The subtree of a node** (`Subtree`) and the **depth facts** (`chain_depth`,
   `depth_lt_of_mem_Subtree`): the descendants of `w` are the nodes `x` with
   `parent^[k] x = w`, and the depth decreases strictly along a parent edge.
2. **The side of an edge** (`sideDown`, `sideUp`, `mem_sideDown`, `sideDown_closed`,
   `sideDown_neighbours`, and their `sideUp` counterparts): the two components the edge
   `v w` cuts the tree into.
3. **The edge-return lemma** (`edge_return`): a walk in a tree that leaves `v` for `w` and
   comes back to `v` without visiting `v` in between comes back **through the same edge**.
   This is the tree property the paper's argument rests on ("the presence of even one cycle
   precludes exploration with stop"), and it is the only use of acyclicity.
4. **Proposition 2.1** (`proposition2_1_vacuous`, vacuous as stated): on the star with
   `A` leaves the robot, starting at the centre, must leave the centre through all the `A`
   ports, and the state at the centre determines the port; hence it needs at least `A`
   states.
5. **Theorem 4.1** (`theorem4_1`): the map that sends a starting node to the state of the
   robot at its first visit of the root is injective: two starting nodes with the same
   state give the same rest of the trajectory, so the robot stops at the same node in both
   runs, contradicting the two different starting nodes.
6. **Algorithm CHOOSE-NEXT** (`chooseNextRobot`): the state is the pair of the entry port
   and the degree of the node entered, plus one initial state; the exit port is
   `(i + 1) mod d`.  The robot has `1 + (A+1)²` states (`chooseNext_card`), that is
   `O(log A)` bits (`chooseNext_bits`).
7. **The memory of the algorithm** (`chooseNext_card`, `chooseNext_bits`): the robot has
   `1 + (A+1)²` states, that is `O(log A)` bits of memory, and it never stops
   (`chooseNext_never_stops`).
8. **Not formalised here:** the *coverage* part of Proposition 2.2 — that the robot
   traverses every edge of the tree.  The paper's argument is the ports-cycle argument
   (between two consecutive visits of the robot to a node the robot comes back through the
   same edge, so the exit ports at that node cycle through `0, 1, …, d - 1`; hence every
   port of a node visited infinitely often is used infinitely often; hence every node is
   visited infinitely often; hence every edge is traversed).  The tree part of the argument
   is formalised here (`edge_return`), the iteration over the visits is not.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| the model of Section 2, p. 589–590 | `PortTree`, `Robot`, `Robot.run`, `PerpetualExploration`, `ExploresWithStop`, `ExploresWithReturn` | DEFINED |
| Proposition 2.1, p. 590 | `proposition2_1_vacuous`, `proposition2_1_bits_vacuous` | PROVED (VACUOUS): the hypothesis asks for exploration with stop of all trees of degree `≤ A`, impossible for `A ≥ 3` by Theorem 3.1; the paper's statement (perpetual exploration) is NOT PROVED |
| Algorithm CHOOSE-NEXT, p. 590 | `chooseNextRobot`, `chooseNextLambda`, `chooseNextDelta` | DEFINED |
| Proposition 2.2, the memory bound `O(log A)` bits, p. 590 | `chooseNext_card`, `chooseNext_bits` | PROVED (the state count only; PARTIAL for Proposition 2.2) |
| Proposition 2.2, the coverage ("the robot traverses all the edges"), p. 590 | — | STATED ONLY (the argument is the ports-cycle argument: between two consecutive visits of the robot to a node the robot comes back through the same edge, so the exit ports at that node cycle; the formalisation of the iteration over the visits is not done here) |
| Proposition 2.2, the bound `2(n-1)` steps, p. 590 | — | STATED ONLY (the paper says "It is easy to see"; the time bound is not one of the survey's obligations and is not formalised) |
| Theorem 3.1, p. 591 | — | STATED ONLY (the construction of the two "proper trees" `T` and `T'` and of the function `f_x` is not formalised) |
| Theorem 3.2, p. 592 | — | STATED ONLY (the same construction, plus the size estimate `n = 2^{O(K)}`) |
| Theorem 4.1, p. 593 | `theorem4_1`, `theorem4_1_bits` | PROVED (for `PortTree`; non-vacuity not witnessed in Lean) |
| Algorithm STACK-OF-PORTS and Theorem 4.2, p. 593–594 | — | STATED ONLY (the stack algorithm; the survey records `O(log² n)` for the return task from Theorem 4.3) |
| Lemma 4.1, p. 594 | — | STATED ONLY (the family of protocols `{Ck}` and their induction) |
| Algorithm EXPLORE and Theorem 4.3, p. 596 | — | STATED ONLY (the family of protocols and the memory analysis) |

## Gaps and errors found in the paper

* The abstract and the introduction say "Ω(log log log n) bits of memory are needed for
  some such trees of size n", but the size of the tree the construction produces is only
  bounded from **above** by `n = 2^{O(K)}`; the paper's own statement of Theorem 3.2 is
  the correct one ("a robot which can explore with stop any `n`-node tree of maximum
  degree 3 must have `Ω(log log log n)`-bit memory"), and the inference needs the size
  estimate to be an *upper* bound, which is what the proof gives.
* Theorem 3.2 as printed says "Hence a robot with `k`-bit memory, where `2^k = K`, fails to
  explore with stop some tree of maximum degree 3 and of size `n = 2^{O(K)}`": the
  exponent `O(K)` hides a constant, so the statement is only meaningful up to that
  constant; the paper does not make the constant explicit.
* The proof of Theorem 3.1 writes "the state of the robot at the first visit of each node
  of this path. Since `a > K`, for some internal nodes `z` and `y` on the path `p₁` this
  state is the same": the pigeonhole applies to the `a` internal nodes of the path and
  `a > K` is what is needed; the text as printed mixes the two counts.

-/

namespace MobilityMatters.Papers.Diks2004Tree

universe u

variable {V : Type} {S : Type}

set_option autoImplicit false

/-! ## The model: trees with locally labelled ports -/

/-- A **tree with locally labelled ports** (Section 2 of the paper): an undirected tree
whose nodes are unlabelled and whose incident edges carry distinct *local* port numbers.

The tree is **rooted** at the node the robot starts from.  The root is not part of the
paper's model; it is the orientation the proofs of the tree property use, and the instances
of the model are the trees together with their start node, so that quantifying over the
instances quantifies over all start nodes, as the paper's tasks require. -/
structure PortTree (V : Type) where
  /-- the node the robot starts from; the tree is rooted there -/
  root : V
  /-- the degree of a node -/
  deg : V → ℕ
  /-- the neighbour reached through a port, together with the port at that neighbour -/
  port : V → ℕ → Option (V × ℕ)
  /-- exactly the ports `0, …, deg v - 1` exist at `v` -/
  exists_port : ∀ v p, (port v p).isSome ↔ p < deg v
  /-- the involution property of the two ends of an edge: the port `q` at `w` leads back to
      `v` and to the port `p` at `v` -/
  inv : ∀ v p w q, port v p = some (w, q) → port w q = some (v, p)
  /-- the ports of a node lead to distinct neighbours: the tree is a simple graph -/
  port_simple : ∀ v p p' w q w' q', port v p = some (w, q) → port v p' = some (w', q') →
    p ≠ p' → w ≠ w'
  /-- an edge never joins a node to itself -/
  no_loop : ∀ v p w q, port v p = some (w, q) → w ≠ v
  /-- the parent of a node; the parent of the root is the root itself -/
  parent : V → V
  /-- the root is its own parent -/
  parent_root : parent root = root
  /-- the depth of a node: its distance to the root -/
  depth : V → ℕ
  /-- the root has depth zero -/
  depth_root : depth root = 0
  /-- the depth decreases by one along a parent edge -/
  depth_parent : ∀ v, v ≠ root → depth (parent v) + 1 = depth v
  /-- every edge is a parent edge: one of its two ends is the parent of the other -/
  parent_edge : ∀ v p w q, port v p = some (w, q) → parent w = v ∨ parent v = w
  /-- the parent of a node is reached through a port of that node -/
  parent_adjacent : ∀ v, v ≠ root → ∃ p q, port v p = some (parent v, q)

/-- Two nodes are **adjacent** when some port of the first leads to the second. -/
def PortTree.Adjacent (T : PortTree V) (u v : V) : Prop :=
  ∃ p q, T.port u p = some (v, q)

/-- The **subtree of `w`**: the node `w` together with all its descendants, that is the
nodes `x` with `parent^[k] x = w` for some `k`. -/
def Subtree (T : PortTree V) (w : V) : Set V := {x | ∃ k, T.parent^[k] x = w}

/-- The **side of the edge `v w` that contains `w`**, when `w` is a child of `v`: it is the
subtree of `w`.  It is one of the two components the edge cuts the tree into. -/
def sideDown (T : PortTree V) (v w : V) (h : T.parent w = v) : Set V := Subtree T w

/-- The **side of the edge `v w` that contains `w`**, when `v` is a child of `w`: it is the
complement of the subtree of `v`.  It is one of the two components the edge cuts the tree
into. -/
def sideUp (T : PortTree V) (v w : V) (h : T.parent v = w) : Set V := Set.univ \ Subtree T v

/-- The node `w` belongs to its own subtree. -/
theorem mem_Subtree_self (T : PortTree V) (w : V) : w ∈ Subtree T w := by
  exact ⟨0, by simp⟩

/-- A child of `w` belongs to the subtree of `w`. -/
theorem mem_Subtree_child (T : PortTree V) {w x : V} (h : T.parent x = w) :
    x ∈ Subtree T w := by
  exact ⟨1, by simp [h]⟩

/-- The subtree relation is transitive. -/
theorem mem_Subtree_trans (T : PortTree V) {w x y : V} (h1 : x ∈ Subtree T w)
    (h2 : y ∈ Subtree T x) : y ∈ Subtree T w := by
  obtain ⟨a, ha⟩ := h1
  obtain ⟨b, hb⟩ := h2
  refine ⟨a + b, ?_⟩
  rw [Function.iterate_add, Function.comp_apply, hb, ha]

/-- The parent of a **proper** descendant of `w` is again a descendant of `w`. -/
theorem mem_Subtree_parent (T : PortTree V) {w x : V} (h : x ∈ Subtree T w) (hne : x ≠ w) :
    T.parent x ∈ Subtree T w := by
  obtain ⟨a, ha⟩ := h
  have ha1 : 1 ≤ a := by
    by_contra hcon
    have ha0 : a = 0 := by omega
    rw [ha0] at ha
    exact hne ha
  have h1 : T.parent^[a - 1] (T.parent x) = T.parent^[a] x := by
    have h3 : T.parent^[a - 1] (T.parent^[1] x) = T.parent^[a] x := by
      have h4 : T.parent^[a - 1] (T.parent^[1] x) = T.parent^[(a - 1) + 1] x := by
        rw [Function.iterate_add, Function.comp_apply]
      rw [h4, show (a - 1) + 1 = a by omega]
    simpa [Function.iterate_succ_apply'] using h3
  refine ⟨a - 1, ?_⟩
  rw [h1, ha]

/-- The only node of depth zero is the root. -/
theorem PortTree.eq_root_of_depth_zero (T : PortTree V) (v : V) (h : T.depth v = 0) :
    v = T.root := by
  by_contra hne
  have h' := T.depth_parent v hne
  omega

/-- **The chain of parents.**  Along the chain of parents of `v` the depth decreases by one
at each step, and the chain has reached the root as soon as the number of steps taken is
at least the depth of `v`. -/
theorem PortTree.chain_depth (T : PortTree V) (v : V) (i : ℕ) :
    T.depth (T.parent^[i] v) = T.depth v - i ∧
      (T.parent^[i] v = T.root ↔ T.depth v ≤ i) := by
  induction i with
  | zero =>
    refine ⟨by simp, ?_⟩
    constructor
    · intro h
      have h' : v = T.root := by simpa using h
      rw [h', T.depth_root]
    · intro h
      have hz : T.depth v = 0 := by omega
      simpa using (T.eq_root_of_depth_zero v hz)
  | succ i ih =>
    obtain ⟨hd, hr⟩ := ih
    have h1 : T.parent^[i + 1] v = T.parent (T.parent^[i] v) := by
      simp [Function.iterate_succ_apply']
    rw [h1]
    by_cases hcase : T.depth v ≤ i
    · -- the chain has already reached the root
      have hy : T.parent^[i] v = T.root := hr.mpr hcase
      refine ⟨?_, ?_⟩
      · rw [hy, T.parent_root, T.depth_root]
        omega
      · constructor
        · intro h
          omega
        · intro h
          rw [hy, T.parent_root]
    · -- the chain has not reached the root yet
      have hy : T.parent^[i] v ≠ T.root := by
        intro hcon
        exact hcase (hr.mp hcon)
      have h2 := T.depth_parent (T.parent^[i] v) hy
      refine ⟨?_, ?_⟩
      · have h3 : T.depth (T.parent (T.parent^[i] v)) + 1 = T.depth v - i := by
          rw [h2, hd]
        omega
      · constructor
        · intro h
          have hz : T.depth (T.parent (T.parent^[i] v)) = 0 := by rw [h, T.depth_root]
          omega
        · intro h
          have hz : T.depth (T.parent (T.parent^[i] v)) = 0 := by omega
          exact T.eq_root_of_depth_zero _ hz

/-- Along the chain of parents the depth decreases by one at each step. -/
theorem PortTree.chain_depth_eq (T : PortTree V) (v : V) :
    ∀ i, i ≤ T.depth v → T.depth (T.parent^[i] v) = T.depth v - i :=
  fun i hi => (T.chain_depth v i).1

/-- The chain of parents of the root is constant. -/
theorem PortTree.parent_iterate_root (T : PortTree V) (a : ℕ) :
    T.parent^[a] T.root = T.root := by
  induction a with
  | zero => simp
  | succ a ih => simp [Function.iterate_succ_apply', ih, T.parent_root]

/-- One step of the chain of parents. -/
theorem PortTree.iterate_succ (T : PortTree V) (x : V) (n : ℕ) :
    T.parent^[n + 1] x = T.parent (T.parent^[n] x) := by
  simp [Function.iterate_succ_apply']

/-- A proper descendant of `w` is strictly deeper than `w`. -/
theorem depth_lt_of_mem_Subtree (T : PortTree V) {w x : V} (h : x ∈ Subtree T w)
    (hne : x ≠ w) : T.depth w < T.depth x := by
  obtain ⟨a, ha⟩ := h
  have ha1 : 1 ≤ a := by
    by_contra hcon
    have ha0 : a = 0 := by omega
    rw [ha0] at ha
    exact hne ha
  obtain ⟨hd, hr⟩ := T.chain_depth x a
  rw [ha] at hd
  by_cases hcase : T.depth x ≤ a
  · -- the chain has reached the root, and `w` is the root
    have hw : w = T.root := ha.symm.trans (hr.mpr hcase)
    rw [hw, T.depth_root]
    have hx : x ≠ T.root := by
      intro hcon
      refine hne ?_
      rw [hcon, PortTree.parent_iterate_root T a] at ha
      exact hcon.trans ha
    have hx1 : 1 ≤ T.depth x := by
      have h' := T.depth_parent x hx
      omega
    omega
  · omega

/-! ### The two sides of an edge -/

/-- `w` is on its own side of the edge `v w`, and `v` is on the other one (the case
`w` is a child of `v`). -/
theorem mem_sideDown (T : PortTree V) (v w : V) (hwne : w ≠ v) (h : T.parent w = v) :
    w ∈ sideDown T v w h ∧ v ∉ sideDown T v w h := by
  refine ⟨mem_Subtree_self T w, ?_⟩
  intro hm
  have hmem : v ∈ Subtree T w := hm
  have h1 := depth_lt_of_mem_Subtree T hmem (fun hc => hwne hc.symm)
  have hxroot : w ≠ T.root := by
    intro hc
    have h2 : T.parent w = v := h
    rw [hc, T.parent_root] at h2
    exact hwne (by rw [hc]; exact h2)
  have h2 := T.depth_parent w hxroot
  rw [h] at h2
  omega

/-- `w` is on its own side of the edge `v w`, and `v` is on the other one (the case
`v` is a child of `w`). -/
theorem mem_sideUp (T : PortTree V) (v w : V) (hwne : w ≠ v) (h : T.parent v = w) :
    w ∈ sideUp T v w h ∧ v ∉ sideUp T v w h := by
  refine ⟨?_, ?_⟩
  · simp only [sideUp, Set.mem_sdiff, Set.mem_univ, true_and]
    intro hm
    have hmem : w ∈ Subtree T v := hm
    have h1 := depth_lt_of_mem_Subtree T hmem (by intro hc; exact hwne hc)
    have hvroot : v ≠ T.root := by
      intro hc
      have h2 : T.parent v = w := h
      rw [hc, T.parent_root] at h2
      exact hwne (h2.symm.trans hc.symm)
    have h2 := T.depth_parent v hvroot
    rw [h] at h2
    omega
  · simp [sideUp, mem_Subtree_self]

/-- The side of the edge `v w` that contains `w` is closed under the edges: a node of the
side, other than `v` itself, has all its neighbours in the side (the case `w` is a child of
`v`). -/
theorem sideDown_closed (T : PortTree V) (v w : V) (hwne : w ≠ v) (h : T.parent w = v)
    {x y : V} (hmem : x ∈ sideDown T v w h) (hxy : T.Adjacent x y) (hy : y ≠ v) :
    y ∈ sideDown T v w h := by
  rcases hxy with ⟨p, q, hport⟩
  rcases T.parent_edge _ _ _ _ hport with hp | hp
  · exact mem_Subtree_trans T hmem (mem_Subtree_child T hp)
  · by_cases hxw : x = w
    · rw [hxw] at hp
      exact absurd (hp.symm.trans h) hy
    · rw [← hp]
      exact mem_Subtree_parent T hmem hxw

/-- The side of the edge `v w` that contains `w` is closed under the edges (the case `v` is
a child of `w`). -/
theorem sideUp_closed (T : PortTree V) (v w : V) (hwne : w ≠ v) (h : T.parent v = w)
    {x y : V} (hmem : x ∈ sideUp T v w h) (hxy : T.Adjacent x y) (hy : y ≠ v) :
    y ∈ sideUp T v w h := by
  simp only [sideUp, Set.mem_sdiff, Set.mem_univ, true_and] at hmem ⊢
  have hnot : x ∉ Subtree T v := hmem
  have hnot' : ¬ ∃ k, T.parent^[k] x = v := by
    simpa [Subtree, Set.mem_setOf_eq] using hnot
  rcases hxy with ⟨p, q, hport⟩
  rcases T.parent_edge _ _ _ _ hport with hp | hp
  · -- `y` is a child of `x`
    intro hyv
    obtain ⟨k, hk⟩ := hyv
    by_cases hk0 : k = 0
    · rw [hk0] at hk
      exact absurd hk hy
    · have hk1 : 1 ≤ k := by omega
      have hmem' : ∃ j, T.parent^[j] x = v := ⟨k - 1, by
        calc T.parent^[k - 1] x = T.parent^[k - 1] (T.parent y) := by rw [hp]
          _ = T.parent^[k] y := by
            have h3 : T.parent^[k - 1] (T.parent^[1] y) = T.parent^[(k - 1) + 1] y := by
              rw [Function.iterate_add, Function.comp_apply]
            have h4 : T.parent y = T.parent^[1] y := by simp
            rw [h4, h3, show (k - 1) + 1 = k by omega]
          _ = v := hk⟩
      exact hnot' hmem'
  · -- `x` is a child of `y`
    intro hyv
    exact hnot' (mem_Subtree_trans T hyv (mem_Subtree_child T hp))

/-- The only neighbour of `v` on its own side of the edge `v w` is `w` (the case `w` is a
child of `v`). -/
theorem sideDown_neighbours (T : PortTree V) (v w : V) (hwne : w ≠ v) (h : T.parent w = v)
    {x : V} (hmem : x ∈ sideDown T v w h) (hxy : T.Adjacent x v) : x = w := by
  have hdw : T.depth w = T.depth v + 1 := by
    have hxroot' : w ≠ T.root := by
      intro hc
      have h2 : T.parent w = v := h
      rw [hc, T.parent_root] at h2
      exact hwne (by rw [hc]; exact h2)
    have h' := T.depth_parent w hxroot'
    rw [h] at h'
    omega
  rcases hxy with ⟨p, q, hport⟩
  rcases T.parent_edge _ _ _ _ hport with hp | hp
  · -- `v` is a child of `x`
    have hvroot : v ≠ T.root := by
      intro hc
      rw [hc] at hp
      simp only [T.parent_root] at hp
      have hnv : v ≠ x := T.no_loop x p v q hport
      exact hnv (hc.trans hp)
    have hdx : T.depth x = T.depth v - 1 := by
      have h' := T.depth_parent v hvroot
      rw [hp] at h'
      omega
    by_contra hne
    have h1 := depth_lt_of_mem_Subtree T hmem hne
    omega
  · -- `x` is a child of `v`
    have hxroot : x ≠ T.root := by
      intro hc
      rw [hc] at hp
      simp only [T.parent_root] at hp
      have hnv : v ≠ x := T.no_loop x p v q hport
      exact hnv (hc.trans hp).symm
    have hdx : T.depth x = T.depth v + 1 := by
      have h' := T.depth_parent x hxroot
      rw [hp] at h'
      omega
    by_contra hne
    have h1 := depth_lt_of_mem_Subtree T hmem hne
    omega

/-- The only neighbour of `v` on its own side of the edge `v w` is `w` (the case `v` is a
child of `w`). -/
theorem sideUp_neighbours (T : PortTree V) (v w : V) (hwne : w ≠ v) (h : T.parent v = w)
    {x : V} (hmem : x ∈ sideUp T v w h) (hxy : T.Adjacent x v) : x = w := by
  simp only [sideUp, Set.mem_sdiff, Set.mem_univ, true_and] at hmem
  have hnot' : ¬ ∃ k, T.parent^[k] x = v := by
    simpa [Subtree, Set.mem_setOf_eq] using hmem
  rcases hxy with ⟨p, q, hport⟩
  rcases T.parent_edge _ _ _ _ hport with hp | hp
  · exact hp.symm.trans h
  · exact absurd (show ∃ k, T.parent^[k] x = v from mem_Subtree_child T hp) hnot'

/-- **The edge-return lemma.**  A walk in a tree that leaves `v` for `w` and comes back to
`v` without visiting `v` in between comes back **through the same edge**: the last step of
the walk is made from `w`.

This is the tree property on which the whole paper rests ("the presence of even one cycle
precludes exploration with stop"): in a tree there is only one way out of the side of the
edge `v w` that does not contain `v`. -/
theorem PortTree.edge_return {T : PortTree V} {x : ℕ → V}
    (hwalk : ∀ t, T.Adjacent (x t) (x (t + 1))) (v w : V)
    (hw : T.Adjacent v w) (hwne : w ≠ v) (t₀ : ℕ) (t : ℕ)
    (ht : t₀ + 2 ≤ t) (htv : x t = v)
    (hfirst : ∀ j, t₀ < j → j < t → x j ≠ v) (h1 : x (t₀ + 1) = w) :
    x (t - 1) = w := by
  rcases hw with ⟨p, q, hport⟩
  have hparent : T.parent w = v ∨ T.parent v = w := T.parent_edge _ _ _ _ hport
  by_cases hcase : T.parent w = v
  · -- `w` is a child of `v`: the walk stays in the subtree of `w`, and the only way back
    -- to `v` is through `w`
    have hmem : ∀ j, t₀ + 1 ≤ j → j < t → x j ∈ sideDown T v w hcase := by
      intro j
      refine Nat.strong_induction_on j ?_
      intro j ih hj hj'
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · rw [h1]
        exact (mem_sideDown T v w hwne hcase).1
      · have hj1 : t₀ + 1 ≤ j - 1 := by omega
        have hjlt : j - 1 < t := by omega
        have hxm : x (j - 1) ∈ sideDown T v w hcase := ih (j - 1) (by omega) hj1 hjlt
        rcases hwalk (j - 1) with ⟨p', q', hport'⟩
        have hport'' : T.port (x (j - 1)) p' = some (x j, q') := by
          have h5 : (j - 1) + 1 = j := by omega
          simpa only [h5] using hport'
        by_cases hxj : x j = v
        · exact absurd hxj (hfirst j (by omega) hj')
        · exact sideDown_closed T v w hwne hcase hxm ⟨p', q', hport''⟩ hxj
    have hmemlast : x (t - 1) ∈ sideDown T v w hcase := hmem (t - 1) (by omega) (by omega)
    rcases hwalk (t - 1) with ⟨p', q', hport'⟩
    rw [show (t - 1) + 1 = t by omega, htv] at hport'
    exact sideDown_neighbours T v w hwne hcase hmemlast ⟨p', q', hport'⟩
  · -- `v` is a child of `w`: the walk stays outside the subtree of `v` until it comes
    -- back, and the only way in is through `w`
    have hup : T.parent v = w := by
      rcases hparent with hp | hp
      · exact absurd hp hcase
      · exact hp
    have hmem : ∀ j, t₀ + 1 ≤ j → j < t → x j ∈ sideUp T v w hup := by
      intro j
      refine Nat.strong_induction_on j ?_
      intro j ih hj hj'
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · rw [h1]
        exact (mem_sideUp T v w hwne hup).1
      · have hj1 : t₀ + 1 ≤ j - 1 := by omega
        have hjlt : j - 1 < t := by omega
        have hxm : x (j - 1) ∈ sideUp T v w hup := ih (j - 1) (by omega) hj1 hjlt
        rcases hwalk (j - 1) with ⟨p', q', hport'⟩
        have hport'' : T.port (x (j - 1)) p' = some (x j, q') := by
          have h5 : (j - 1) + 1 = j := by omega
          simpa only [h5] using hport'
        by_cases hxj : x j = v
        · exact absurd hxj (hfirst j (by omega) hj')
        · exact sideUp_closed T v w hwne hup hxm ⟨p', q', hport''⟩ hxj
    have hmemlast : x (t - 1) ∈ sideUp T v w hup := hmem (t - 1) (by omega) (by omega)
    rcases hwalk (t - 1) with ⟨p', q', hport'⟩
    rw [show (t - 1) + 1 = t by omega, htv] at hport'
    exact sideUp_neighbours T v w hwne hup hmemlast ⟨p', q', hport'⟩

/-- The root has a neighbour, provided the tree has more than one node: the chain of
parents of any other node reaches the root, and every step of the chain is an edge. -/
theorem PortTree.root_has_neighbour (T : PortTree V) {v : V} (hv : v ≠ T.root) :
    ∃ x, T.parent x = T.root ∧ x ≠ T.root ∧ T.Adjacent T.root x := by
  have hd : 1 ≤ T.depth v := by
    by_contra hcon
    have h0 : T.depth v = 0 := by omega
    exact hv (T.eq_root_of_depth_zero v h0)
  have hprev : T.parent^[T.depth v - 1] v ≠ T.root := by
    intro hc
    have hz : T.depth (T.parent^[T.depth v - 1] v) = 0 := by rw [hc, T.depth_root]
    have h' := (T.chain_depth v (T.depth v - 1)).1
    rw [hz] at h'
    omega
  have hpx : T.parent (T.parent^[T.depth v - 1] v) = T.root := by
    have h4 : (T.depth v - 1) + 1 = T.depth v := by omega
    have h3 : T.parent^[T.depth v] v = T.parent (T.parent^[T.depth v - 1] v) := by
      rw [← h4]
      exact PortTree.iterate_succ T v (T.depth v - 1)
    have h2 : T.parent^[T.depth v] v = T.root := by
      have h' := T.chain_depth v (T.depth v)
      exact h'.2.mpr (Nat.le_refl _)
    rw [← h3, h2]
  refine ⟨T.parent^[T.depth v - 1] v, hpx, hprev, ?_⟩
  obtain ⟨p, q, hp⟩ := T.parent_adjacent (T.parent^[T.depth v - 1] v) hprev
  rw [hpx] at hp
  refine ⟨q, p, ?_⟩
  exact T.inv _ p _ q hp

/-! ## The robot -/

/-- A **robot with `k`-bit memory** (Section 2 of the paper): a deterministic state machine
with `K = 2^k` states, an initial state, and a set of final states.

* `init` is the initial state;
* `lambda` is the output: the local port number the robot leaves the node by;
* `delta` is the transition: it reads the entry port and the degree of the node entered;
* `final` is the set of final states: the robot stops when it enters one of them. -/
structure Robot (S : Type) where
  /-- the initial state -/
  init : S
  /-- the exit port, as a function of the state -/
  lambda : S → ℕ
  /-- the transition on the input (entry port, degree) -/
  delta : S → ℕ → ℕ → S
  /-- the final states: the robot stops when it enters one of them -/
  final : S → Bool

/-- One step of the robot.  In a final state the robot stops where it is.  Otherwise it
leaves the current node by the port `lambda s` and reads the input (entry port, degree) at
the node it reaches.  If the current node has no such port the robot cannot move; it then
stays put, and never explores anything. -/
def Robot.step (R : Robot S) (T : PortTree V) (c : V × S) : V × S :=
  if R.final c.2 then c
  else
    match T.port c.1 (R.lambda c.2) with
    | none => c
    | some (w, q) => (w, R.delta c.2 q (T.deg w))

/-- The run of the robot on the tree `T`, started at the node `v₀`. -/
def Robot.run (R : Robot S) (T : PortTree V) (v₀ : V) : ℕ → V × S
  | 0 => (v₀, R.init)
  | t + 1 => R.step T (R.run T v₀ t)

/-- The node the robot occupies at time `t`. -/
def Robot.pos (R : Robot S) (T : PortTree V) (v₀ : V) (t : ℕ) : V :=
  (R.run T v₀ t).1

/-- The state of the robot at time `t`. -/
def Robot.st (R : Robot S) (T : PortTree V) (v₀ : V) (t : ℕ) : S :=
  (R.run T v₀ t).2

/-- Once the robot is in a final state it never moves again. -/
theorem Robot.run_stable (R : Robot S) (T : PortTree V) (v₀ : V) {t : ℕ}
    (h : R.final (R.run T v₀ t).2 = true) : ∀ k, R.run T v₀ (t + k) = R.run T v₀ t := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have hstep : R.step T (R.run T v₀ (t + k)) = R.run T v₀ t := by
      rw [ih]
      simp [Robot.step, h]
    have hrun : R.run T v₀ (t + (k + 1)) = R.step T (R.run T v₀ (t + k)) := by
      rw [show t + (k + 1) = (t + k) + 1 by omega]
      rfl
    rw [hrun, hstep]

/-- The robot **crosses** the edge at `v` through the port `p` at time `s`: it is at `v` in
a non-final state whose exit port is `p`. -/
def Robot.crosses (R : Robot S) (T : PortTree V) (v₀ : V) (s : ℕ) (v : V) (p : ℕ) : Prop :=
  (R.run T v₀ s).1 = v ∧ R.lambda (R.run T v₀ s).2 = p ∧
    R.final (R.run T v₀ s).2 = false

/-- The robot has crossed the edge at `v` through the port `p` at some time before `t`. -/
def Robot.traversed (R : Robot S) (T : PortTree V) (v₀ : V) (t : ℕ) (v : V) (p : ℕ) : Prop :=
  ∃ s < t, R.crosses T v₀ s v p

/-- The robot **traverses all the edges** of the tree. -/
def TraversesAllEdges (R : Robot S) (T : PortTree V) (v₀ : V) : Prop :=
  ∀ v p, (T.port v p).isSome → ∃ t, R.traversed T v₀ t v p

/-- The robot **never stops**. -/
def NeverStops (R : Robot S) (T : PortTree V) (v₀ : V) : Prop :=
  ∀ t, R.final (R.run T v₀ t).2 = false

/-- **Perpetual exploration** (Section 2 of the paper): the robot has to traverse all the
edges of the tree but is not required to stop. -/
def PerpetualExploration (R : Robot S) (T : PortTree V) (v₀ : V) : Prop :=
  TraversesAllEdges R T v₀ ∧ NeverStops R T v₀

/-- **Exploration with stop** (Section 2 of the paper): starting at any node of the tree,
the robot has to traverse all the edges and stop at some node. -/
def ExploresWithStop (R : Robot S) (T : PortTree V) (v₀ : V) : Prop :=
  ∃ h, R.final (R.run T v₀ h).2 = true ∧
    ∀ v p, (T.port v p).isSome → ∃ t ≤ h, R.traversed T v₀ t v p

/-- **Exploration with return** (Section 2 of the paper): starting at any node of the tree,
the robot has to traverse all the edges and stop at the **starting** node. -/
def ExploresWithReturn (R : Robot S) (T : PortTree V) (v₀ : V) : Prop :=
  ∃ h, R.final (R.run T v₀ h).2 = true ∧ (R.run T v₀ h).1 = v₀ ∧
    ∀ v p, (T.port v p).isSome → ∃ t ≤ h, R.traversed T v₀ t v p

/-! ## Proposition 2.1: a robot exploring all the trees of degree `A` needs `A` states -/

/-- The degree of a node of the **star** with `A` leaves: the centre has degree `A`, every
leaf has degree one. -/
def starDeg (A : ℕ) (v : Fin (A + 1)) : ℕ := if v.val = 0 then A else 1

/-- The port `p` of the centre of the **star**: it leads to the leaf `p + 1`, whose only
port is `0`. -/
def starCentrePort (A : ℕ) (p : ℕ) (hp : p < A) : Option (Fin (A + 1) × ℕ) :=
  some (⟨p + 1, by omega⟩, 0)

/-- The only port of the leaf `i` of the **star**: it leads to the centre, whose port
number is `i - 1`. -/
def starLeafPort (A : ℕ) (i : ℕ) (hi : i ≤ A) : Option (Fin (A + 1) × ℕ) :=
  some (⟨0, by omega⟩, i - 1)

/-- The ports of the **star** with `A` leaves: the centre `0` is joined to the leaf `p + 1`
through its port `p`, and the leaf `i` is joined to the centre through its only port. -/
def starPort (A : ℕ) (v : Fin (A + 1)) (p : ℕ) : Option (Fin (A + 1) × ℕ) :=
  if h : v.val = 0 then
    if h2 : p < A then starCentrePort A p h2 else none
  else if h3 : p = 0 then starLeafPort A v.val (Nat.lt_succ_iff.mp v.isLt) else none

/-- The port map of the star at the centre, unfolded. -/
theorem starPort_centre (A : ℕ) (v : Fin (A + 1)) (hv : v.val = 0) (p : ℕ) :
    starPort A v p = (if h2 : p < A then starCentrePort A p h2 else none) := by
  rw [starPort, dif_pos hv]

/-- The port map of the star at a leaf, unfolded. -/
theorem starPort_leaf (A : ℕ) (v : Fin (A + 1)) (hv : 1 ≤ v.val) (p : ℕ) :
    starPort A v p = (if h3 : p = 0 then starLeafPort A v.val (Nat.lt_succ_iff.mp v.isLt)
      else none) := by
  rw [starPort, dif_neg (by omega)]

/-- The **star** with `A` leaves: the centre `0` is joined to the `A` leaves `1, …, A`. -/
def starTree (A : ℕ) : PortTree (Fin (A + 1)) where
  root := ⟨0, by omega⟩
  deg := starDeg A
  port := starPort A
  exists_port := by
    intro v p
    show (starPort A v p).isSome ↔ p < starDeg A v
    by_cases hv : v.val = 0
    · rw [starPort_centre A v hv p]
      by_cases hp : p < A
      · rw [dif_pos hp]
        simp [starCentrePort, starDeg, hv, hp]
      · rw [dif_neg hp]
        simp [starDeg, hv, hp]
    · have hv1 : 1 ≤ v.val := by omega
      rw [starPort_leaf A v hv1 p]
      by_cases hp : p = 0
      · rw [dif_pos hp]
        simp [starLeafPort, starDeg, hv, hp]
      · rw [dif_neg hp]
        simp [starDeg, hv, hp]
  inv := by
    intro v p w q h
    by_cases hv : v.val = 0
    · -- the port is at the centre
      have hp : p < A := by
        have h1 : (starPort A v p).isSome := by rw [h]; simp
        rw [starPort_centre A v hv p] at h1
        by_cases h2 : p < A
        · rw [dif_pos h2] at h1
          simp [starCentrePort] at h1
          exact h2
        · rw [dif_neg h2] at h1
          simp at h1
      rw [starPort_centre A v hv p, dif_pos hp] at h
      rw [starCentrePort] at h
      have h' : (⟨p + 1, by omega⟩, 0) = (w, q) := Option.some.inj h
      injection h' with h1 h2
      have h3 : starPort A w q = some (v, p) := by
        rw [← h1, ← h2]
        rw [starPort_leaf A ⟨p + 1, by omega⟩ (by simp) 0]
        rw [dif_pos rfl]
        rw [starLeafPort]
        have hsub : (p + 1) - 1 = p := by omega
        rw [hsub]
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · apply Fin.ext
          rw [show v = ⟨0, by omega⟩ by apply Fin.ext; simp [hv]]
        · simp [hp]
      exact h3
    · -- the port is at a leaf
      have hv1 : 1 ≤ v.val := by omega
      have hp : p = 0 := by
        have h1 : (starPort A v p).isSome := by rw [h]; simp
        rw [starPort_leaf A v hv1 p] at h1
        by_cases h2 : p = 0
        · rw [dif_pos h2] at h1
          simp [starLeafPort] at h1
          exact h2
        · rw [dif_neg h2] at h1
          simp at h1
      rw [starPort_leaf A v hv1 p, dif_pos hp] at h
      rw [starLeafPort] at h
      have h' : (⟨0, by omega⟩, v.val - 1) = (w, q) := Option.some.inj h
      injection h' with h1 h2
      have h3 : starPort A w q = some (v, p) := by
        rw [← h1, ← h2]
        rw [starPort_centre A ⟨0, by omega⟩ (by simp) (v.val - 1)]
        have hlt : v.val - 1 < A := by
          have hvlt : v.val ≤ A := by omega
          omega
        rw [dif_pos hlt]
        rw [starCentrePort]
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · apply Fin.ext
          simp only [Fin.val_mk]
          have hvv : (↑v : ℕ) = v.val := rfl
          omega
        · simp [hp]
      exact h3
  port_simple := by
    intro v p p' w q w' q' h h2 hpne
    by_cases hv : v.val = 0
    · rw [starPort_centre A v hv p] at h
      rw [starPort_centre A v hv p'] at h2
      by_cases hp : p < A
      · rw [dif_pos hp] at h
        by_cases hp2 : p' < A
        · rw [dif_pos hp2] at h2
          rw [starCentrePort] at h h2
          have h' : (⟨p + 1, by omega⟩, 0) = (w, q) := Option.some.inj h
          have h'' : (⟨p' + 1, by omega⟩, 0) = (w', q') := Option.some.inj h2
          injection h' with h1 h2'
          injection h'' with h3 h4
          by_contra hcon
          have e1 := congrArg Fin.val h1
          have e2 := congrArg Fin.val h3
          have e3 := congrArg Fin.val hcon
          simp only [Fin.val_mk] at e1 e2
          have hval : p + 1 = p' + 1 := by omega
          omega
        · rw [dif_neg hp2] at h2
          exact absurd h2 (by simp)
      · rw [dif_neg hp] at h
        exact absurd h (by simp)
    · have hv1 : 1 ≤ v.val := by omega
      rw [starPort_leaf A v hv1 p] at h
      rw [starPort_leaf A v hv1 p'] at h2
      by_cases hp : p = 0
      · rw [dif_pos hp] at h
        by_cases hp2 : p' = 0
        · rw [dif_pos hp2] at h2
          rw [starLeafPort] at h h2
          have h' : (⟨0, by omega⟩, v.val - 1) = (w, q) := Option.some.inj h
          have h'' : (⟨0, by omega⟩, v.val - 1) = (w', q') := Option.some.inj h2
          injection h' with h1 h2'
          injection h'' with h3 h4
          exact absurd (hp.trans hp2.symm) hpne
        · rw [dif_neg hp2] at h2
          exact absurd h2 (by simp)
      · rw [dif_neg hp] at h
        exact absurd h (by simp)
  no_loop := by
    intro v p w q h
    by_cases hv : v.val = 0
    · rw [starPort_centre A v hv p] at h
      by_cases hp : p < A
      · rw [dif_pos hp] at h
        rw [starCentrePort] at h
        have h' : (⟨p + 1, by omega⟩, 0) = (w, q) := Option.some.inj h
        injection h' with h1 h2
        have hwn : w ≠ v := by
          intro hcon
          have e1 := congrArg Fin.val h1
          have e3 := congrArg Fin.val hcon
          simp only [Fin.val_mk] at e1
          have hval : p + 1 = v.val := by omega
          simp [hv] at hval
        exact hwn
      · rw [dif_neg hp] at h
        exact absurd h (by simp)
    · have hv1 : 1 ≤ v.val := by omega
      rw [starPort_leaf A v hv1 p] at h
      by_cases hp : p = 0
      · rw [dif_pos hp] at h
        rw [starLeafPort] at h
        have h' : (⟨0, by omega⟩, v.val - 1) = (w, q) := Option.some.inj h
        injection h' with h1 h2
        have hwn : w ≠ v := by
          intro hcon
          have e1 := congrArg Fin.val h1
          have e3 := congrArg Fin.val hcon
          simp only [Fin.val_mk] at e1
          have hval : (0 : ℕ) = v.val := by omega
          omega
        exact hwn
      · rw [dif_neg hp] at h
        exact absurd h (by simp)
  parent := fun v => if v.val = 0 then v else ⟨0, by omega⟩
  parent_root := by
    simp [show ((⟨0, by omega⟩ : Fin (A + 1)) : Fin (A + 1)).val = 0 by rfl]
  depth := fun v => if v.val = 0 then 0 else 1
  depth_root := by
    simp [show ((⟨0, by omega⟩ : Fin (A + 1)) : Fin (A + 1)).val = 0 by rfl]
  depth_parent := by
    intro v hv
    by_cases hvv : v.val = 0
    · have : v = (⟨0, by omega⟩ : Fin (A + 1)) := by apply Fin.ext; omega
      exact absurd this hv
    · have hv1 : 1 ≤ v.val := by omega
      have hparent : (if v.val = 0 then v else ⟨0, by omega⟩ : Fin (A + 1)) = ⟨0, by omega⟩ := by
        simp [hvv]
      have hdepth : (if v.val = 0 then 0 else 1 : ℕ) = 1 := by simp [hvv]
      have hdepth0 : (if (⟨0, by omega⟩ : Fin (A + 1)).val = 0 then 0 else 1 : ℕ) = 0 := by rfl
      simp only [hparent, hdepth, hdepth0]
      rfl
  parent_edge := by
    intro v p w q h
    by_cases hv : v.val = 0
    · rw [starPort_centre A v hv p] at h
      by_cases hp : p < A
      · rw [dif_pos hp] at h
        rw [starCentrePort] at h
        have h' : (⟨p + 1, by omega⟩, 0) = (w, q) := Option.some.inj h
        injection h' with h1 h2
        have hval : (⟨p + 1, by omega⟩ : Fin (A + 1)).val ≠ 0 := by simp
        exact Or.inl (by
          simp [hval, show v = ⟨0, by omega⟩ by apply Fin.ext; simp [hv]])
      · rw [dif_neg hp] at h
        exact absurd h (by simp)
    · have hv1 : 1 ≤ v.val := by omega
      rw [starPort_leaf A v hv1 p] at h
      by_cases hp : p = 0
      · rw [dif_pos hp] at h
        rw [starLeafPort] at h
        have h' : (⟨0, by omega⟩, v.val - 1) = (w, q) := Option.some.inj h
        injection h' with h1 h2
        exact Or.inr (by
          simp [show v.val ≠ 0 by omega, h1])
      · rw [dif_neg hp] at h
        exact absurd h (by simp)
  parent_adjacent := by
    intro v hv
    by_cases hvv : v.val = 0
    · have : v = (⟨0, by omega⟩ : Fin (A + 1)) := by apply Fin.ext; omega
      exact absurd this hv
    · have hv1 : 1 ≤ v.val := by omega
      refine ⟨0, v.val - 1, ?_⟩
      rw [starPort_leaf A v hv1 0, dif_pos rfl, starLeafPort]
      have hparent : (if v.val = 0 then v else ⟨0, by omega⟩ : Fin (A + 1)) = ⟨0, by omega⟩ := by
        simp [show v.val ≠ 0 by omega]
      rw [hparent]

/-- **Proposition 2.1, as stated here: VACUOUS** (p. 590 of the paper): a robot that explores
with stop every tree of maximum degree `A` has at least `A` states, that is at least `⌈log A⌉`
bits of memory.

**Audit (22 Oct 2026):** the hypothesis `hex` (exploration *with stop* of every tree of degree
`≤ A`) is unsatisfiable for `A ≥ 3` by the paper's Theorem 3.1, so the theorem is vacuous
there; for `A ≤ 2` the conclusion is only `A ≤ |S|`.  The paper's Proposition 2.1 is about
perpetual exploration; restating `hex` with `TraversesAllEdges` would fix this.

The proof is the paper's: "a robot exploring a star with `A` leaves needs at least `A`
states: if it has fewer states then, starting at the center of the star it could never
enter some ports".  The state at the centre determines the port the robot leaves by, and
the ports of the centre lead to the `A` distinct leaves. -/
theorem proposition2_1_vacuous {A : ℕ} {S : Type} [Fintype S] (R : Robot S) (hA : 1 ≤ A)
    (hex : ∀ {V : Type} [Fintype V] (T : PortTree V) (hdeg : ∀ v, T.deg v ≤ A)
      (hn : 2 ≤ Fintype.card V), ExploresWithStop R T T.root) : A ≤ Fintype.card S := by
  classical
  have hstar : ExploresWithStop R (starTree A) (starTree A).root := by
    refine hex (starTree A) ?_ ?_
    · intro v
      show starDeg A v ≤ A
      by_cases hv : v.val = 0
      · simp [starDeg, hv]
      · have hv1 : 1 ≤ v.val := by omega
        have hvA : v.val ≤ A := by omega
        simp [starDeg, hv]
        omega
    · have : 2 ≤ Fintype.card (Fin (A + 1)) := by simp [Fintype.card_fin, hA]
      exact this
  obtain ⟨h, hhalt, hall⟩ := hstar
  -- for every port of the centre there is a time at which the robot crosses the
  -- corresponding edge, and the state at that time determines the port
  have hcross : ∀ p : Fin A, ∃ s : ℕ,
      R.crosses (starTree A) (starTree A).root s (starTree A).root p.val := by
    intro p
    have his : (starPort A (starTree A).root p.val).isSome := by
      have hroot : (starTree A).root.val = 0 := rfl
      have hlt : p.val < A := p.isLt
      rw [starPort_centre A (starTree A).root hroot p.val, dif_pos hlt]
      simp [starCentrePort]
    obtain ⟨t, ht, htra⟩ := hall (starTree A).root p.val his
    obtain ⟨s, hs, hcross⟩ := htra
    exact ⟨s, hcross⟩
  -- the states at the first crossing times are pairwise distinct
  have hinj : Function.Injective (fun p : Fin A =>
      (R.run (starTree A) (starTree A).root (Nat.find (hcross p))).2) := by
    intro p p' h
    have hlam : R.lambda (R.run (starTree A) (starTree A).root (Nat.find (hcross p))).2 = p.val := by
      have hc := Nat.find_spec (hcross p)
      exact hc.2.1
    have hlam' : R.lambda (R.run (starTree A) (starTree A).root (Nat.find (hcross p'))).2
        = p'.val := by
      have hc := Nat.find_spec (hcross p')
      exact hc.2.1
    have heq : (R.run (starTree A) (starTree A).root (Nat.find (hcross p))).2 =
        (R.run (starTree A) (starTree A).root (Nat.find (hcross p'))).2 := h
    rw [heq] at hlam
    rw [hlam'] at hlam
    exact Fin.ext hlam.symm
  have hcard := Fintype.card_le_of_injective
    (fun p : Fin A => (R.run (starTree A) (starTree A).root (Nat.find (hcross p))).2) hinj
  rw [Fintype.card_fin] at hcard
  exact hcard

/-- **Proposition 2.1 in bits, as stated here: VACUOUS** (see `proposition2_1_vacuous`).
A robot whose state set has at most `2 ^ b` elements and
that explores with stop every tree of maximum degree `A` needs at least `⌈log A⌉` bits of
memory. -/
theorem proposition2_1_bits_vacuous {A b : ℕ} {S : Type} [Fintype S] (R : Robot S) (hA : 1 ≤ A)
    (hb : Fintype.card S ≤ 2 ^ b)
    (hex : ∀ {V : Type} [Fintype V] (T : PortTree V) (hdeg : ∀ v, T.deg v ≤ A)
      (hn : 2 ≤ Fintype.card V), ExploresWithStop R T T.root) : Nat.clog 2 A ≤ b := by
  have h1 : A ≤ Fintype.card S := proposition2_1_vacuous R hA hex
  have h2 : A ≤ 2 ^ b := le_trans h1 hb
  exact (Nat.clog_le_iff_le_pow (b := 2) (by omega) (x := A) (y := b)).mpr h2

/-! ## Algorithm CHOOSE-NEXT -/

/-- The state of the robot of **Algorithm CHOOSE-NEXT** (Section 2 of the paper): the port
by which it entered the node it occupies, together with the degree of that node; or the
initial state, from which the robot leaves by the port `0`. -/
abbrev ChooseNextState (A : ℕ) : Type := Option (Fin (A + 1) × Fin (A + 1))

/-- The exit port of the robot of CHOOSE-NEXT: the successor of the port by which it
entered the node, in the cyclic order of the ports of that node.  In the paper's
numbering (ports `1, …, d`) this is the rule "leave by port `(i mod d) + 1`". -/
def chooseNextLambda {A : ℕ} : ChooseNextState A → ℕ
  | none => 0
  | some (p, d) => if d.val = 0 then 0 else (p.val + 1) % d.val

/-- The transition of the robot of CHOOSE-NEXT: it remembers the port by which it entered
the node and the degree of that node. -/
def chooseNextDelta {A : ℕ} (_ : ChooseNextState A) (q : ℕ) (d : ℕ) : ChooseNextState A :=
  some (⟨min q A, by omega⟩, ⟨min d A, by omega⟩)

/-- **Algorithm CHOOSE-NEXT** (Section 2 of the paper): "The robot leaves the starting node
by port 1.  After entering any node of degree `d` by port `i`, the robot leaves it by port
`(i mod d) + 1`."  Here the ports are numbered `0, …, d - 1`, so the rule reads "leave by
port `(i + 1) mod d`" and the starting node is left by the port `0`. -/
def chooseNextRobot (A : ℕ) : Robot (ChooseNextState A) where
  init := none
  lambda := chooseNextLambda
  delta := chooseNextDelta
  final := fun _ => false

/-- **The memory of Algorithm CHOOSE-NEXT.**  The robot has `1 + (A+1)²` states on trees of
maximum degree `A`: the initial state, and the pairs of a port and a degree. -/
theorem chooseNext_card (A : ℕ) : Fintype.card (ChooseNextState A) = 1 + (A + 1) ^ 2 := by
  simp [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **The memory of Algorithm CHOOSE-NEXT in bits.**  The robot uses at most
`⌈log₂ (1 + (A+1)²)⌉ ≤ 2⌈log₂ (A+1)⌉ + 1` bits of memory, that is `O(log A)` bits. -/
theorem chooseNext_bits (A : ℕ) :
    Nat.clog 2 (1 + (A + 1) ^ 2) ≤ 2 * Nat.clog 2 (A + 1) + 1 := by
  apply (Nat.clog_le_iff_le_pow (b := 2) (by omega)).2
  have h1 : A + 1 ≤ 2 ^ Nat.clog 2 (A + 1) := Nat.le_pow_clog (by omega) _
  have h2 : 2 ^ (2 * Nat.clog 2 (A + 1) + 1) = 2 * (2 ^ Nat.clog 2 (A + 1)) ^ 2 := by
    rw [show 2 * Nat.clog 2 (A + 1) + 1 = (2 * Nat.clog 2 (A + 1)).succ by omega, pow_succ]
    ring
  rw [h2]
  have h3 : (A + 1) ^ 2 ≤ (2 ^ Nat.clog 2 (A + 1)) ^ 2 := by
    have h3' := Nat.pow_le_pow_left (by omega : A + 1 ≤ 2 ^ Nat.clog 2 (A + 1)) 2
    simpa using h3'
  have h4 : 1 + (A + 1) ^ 2 ≤ 2 * (A + 1) ^ 2 := by
    have h5 : 1 ≤ (A + 1) ^ 2 := by
      have h5' := Nat.pow_le_pow_left (by omega : 1 ≤ A + 1) 2
      simpa using h5'
    omega
  omega

/-- The robot of CHOOSE-NEXT **never stops**. -/
theorem chooseNext_never_stops {A : ℕ} (T : PortTree V) (v₀ : V) (t : ℕ) :
    (chooseNextRobot A).final ((chooseNextRobot A).run T v₀ t).2 = false := rfl

/-! ## Theorem 4.1: exploration with return needs `n` states -/

/-- Two runs of the robot on the same tree that are in the same state at the same node
follow the same trajectory from then on. -/
theorem Robot.run_eq_of_eq {R : Robot S} {T : PortTree V} {u₁ u₂ : V} {t₁ t₂ : ℕ}
    (h : R.run T u₁ t₁ = R.run T u₂ t₂) : ∀ k, R.run T u₁ (t₁ + k) = R.run T u₂ (t₂ + k) := by
  intro k
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have hrun : R.run T u₁ (t₁ + (k + 1)) = R.step T (R.run T u₁ (t₁ + k)) := by
      rw [show t₁ + (k + 1) = (t₁ + k) + 1 by omega]
      rfl
    have hrun' : R.run T u₂ (t₂ + (k + 1)) = R.step T (R.run T u₂ (t₂ + k)) := by
      rw [show t₂ + (k + 1) = (t₂ + k) + 1 by omega]
      rfl
    rw [hrun, hrun', ih]

/-- **Theorem 4.1** (p. 593 of the paper): a robot that explores with return a tree of `n`
nodes has at least `n` states, that is at least `⌈log n⌉` bits of memory.

The proof is the paper's: "for any node `u`, let `S_u` be the state of the robot at the
first visit of `v` when `u` is the node at which the robot starts.  Since the robot has
fewer than `n` states, for two different starting nodes `u₁` and `u₂` we have
`S_{u₁} = S_{u₂}`.  Hence the part of the trajectory of the robot after the first visit of
`v` is the same, regardless of whether it started at `u₁` or at `u₂`.  Consequently, the
node at which the robot stops is the same in both cases.  This cannot be both `u₁` and
`u₂`, which contradicts the definition of exploration with return."

The argument does not use the tree structure, but the theorem is stated and proved here for
`PortTree` only. -/
theorem theorem4_1 {n : ℕ} {S : Type} [Fintype S] [Fintype V] (R : Robot S) (T : PortTree V)
    (hsize : Fintype.card V = n) (hn : 2 ≤ n)
    (hex : ∀ v₀ : V, ExploresWithReturn R T v₀) : n ≤ Fintype.card S := by
  classical
  -- there is a node other than the root
  have hother : ∃ x : V, x ≠ T.root := by
    by_contra hcon
    push_neg at hcon
    have hinj : Function.Injective (fun _ : V => (0 : Fin 1)) := by
      intro a b _
      rw [hcon a, hcon b]
    have hcard : Fintype.card V ≤ Fintype.card (Fin 1) :=
      Fintype.card_le_of_injective (f := fun _ : V => (0 : Fin 1)) hinj
    simp at hcard
    omega
  -- the robot visits the root, from every start node
  have hvisits : ∀ u : V, ∃ t, R.pos T u t = T.root := by
    intro u
    obtain ⟨y, hy⟩ := hother
    obtain ⟨x, hparent, hxne, hadj⟩ := T.root_has_neighbour (v := y) hy
    obtain ⟨p, q, hport⟩ := hadj
    obtain ⟨h, hhalt, hstop, hall⟩ := hex u
    have his : (T.port T.root p).isSome := by rw [hport]; simp
    obtain ⟨t, ht, htra⟩ := hall T.root p his
    obtain ⟨s, hs, hcross⟩ := htra
    exact ⟨s, hcross.1⟩
  -- the time of the first visit of the root
  have hfirst : ∀ u : V, R.pos T u (Nat.find (hvisits u)) = T.root ∧
      ∀ j < Nat.find (hvisits u), R.pos T u j ≠ T.root := by
    intro u
    have hexu : ∃ t, R.pos T u t = T.root := hvisits u
    exact ⟨Nat.find_spec hexu, fun j hj => fun hcon => (Nat.find_min hexu hj) hcon⟩
  -- the first time the robot is in a final state
  have hhalt : ∀ u : V, ∃ h, R.final (R.run T u h).2 = true ∧
      ∀ j < h, R.final (R.run T u j).2 = false := by
    intro u
    obtain ⟨h, hhalt, _, _⟩ := hex u
    have hexu : ∃ t, R.final (R.run T u t).2 = true := ⟨h, hhalt⟩
    set h' := Nat.find hexu with hh'
    have hspec : R.final (R.run T u h').2 = true := Nat.find_spec hexu
    have hmin : ∀ j < h', R.final (R.run T u j).2 = false := by
      intro j hj
      exact Bool.eq_false_of_not_eq_true (fun hcon => absurd hcon (Nat.find_min hexu hj))
    exact ⟨h', hspec, hmin⟩
  -- **the robot visits the root before it stops**: the robot has to cross an edge at the
  -- root, and it does not stop before crossing it
  have hbefore : ∀ u : V, ∃ hs, R.final (R.run T u hs).2 = true ∧
      (∀ j < hs, R.final (R.run T u j).2 = false) ∧ Nat.find (hvisits u) ≤ hs := by
    intro u
    obtain ⟨y, hy⟩ := hother
    obtain ⟨x, hparent, hxne, hadj⟩ := T.root_has_neighbour (v := y) hy
    obtain ⟨p, q, hport⟩ := hadj
    obtain ⟨h, hfinal, hpos, hall⟩ := hex u
    have hexu : ∃ t, R.final (R.run T u t).2 = true := ⟨h, hfinal⟩
    set hs := Nat.find hexu with hs'
    have hspec : R.final (R.run T u hs).2 = true := Nat.find_spec hexu
    have hmin : ∀ j < hs, R.final (R.run T u j).2 = false := by
      intro j hj
      exact Bool.eq_false_of_not_eq_true (fun hcon => absurd hcon (Nat.find_min hexu hj))
    have his : (T.port T.root p).isSome := by rw [hport]; simp
    obtain ⟨t, ht, htra⟩ := hall T.root p his
    obtain ⟨s, hs2, hcross⟩ := htra
    -- the robot is at the root at time `s` and is not in a final state there
    have hnotfinal : R.final (R.run T u s).2 = false := hcross.2.2
    have hlt : s < hs := by
      by_contra hcon
      have hle : hs ≤ s := by omega
      have hstable := R.run_stable T u hspec (s - hs)
      rw [Nat.add_sub_of_le hle] at hstable
      have hfin : R.final (R.run T u s).2 = true := by
        rw [hstable]
        exact hspec
      rw [hnotfinal] at hfin
      exact Bool.noConfusion hfin
    refine ⟨hs, hspec, hmin, ?_⟩
    have hle : Nat.find (hvisits u) ≤ s := Nat.find_min' (hvisits u) hcross.1
    omega
  -- the map from the start nodes to the state at the first visit of the root is injective
  have hinj : Function.Injective (fun u : V => (R.run T u (Nat.find (hvisits u))).2) := by
    intro u₁ u₂ heq
    obtain ⟨ht₁, hmin₁⟩ := hfirst u₁
    obtain ⟨ht₂, hmin₂⟩ := hfirst u₂
    have hpos1 : (R.run T u₁ (Nat.find (hvisits u₁))).1 = T.root := ht₁
    have hpos2 : (R.run T u₂ (Nat.find (hvisits u₂))).1 = T.root := ht₂
    have h1 : (R.run T u₁ (Nat.find (hvisits u₁))).1
        = (R.run T u₂ (Nat.find (hvisits u₂))).1 := by
      rw [hpos1, hpos2]
    have h2 : (R.run T u₁ (Nat.find (hvisits u₁))).2
        = (R.run T u₂ (Nat.find (hvisits u₂))).2 := by
      simpa using heq
    have hsame : R.run T u₁ (Nat.find (hvisits u₁)) = R.run T u₂ (Nat.find (hvisits u₂)) :=
      Prod.ext h1 h2
    have hagree := Robot.run_eq_of_eq hsame
    -- the robot stops at `u₁` and at `u₂` respectively
    obtain ⟨hs₁, hfin₁, hmin₁', hle₁'⟩ := hbefore u₁
    obtain ⟨hs₂, hfin₂, hmin₂', hle₂'⟩ := hbefore u₂
    have hstop₁ : (R.run T u₁ hs₁).1 = u₁ := by
      obtain ⟨hstop, hfin, hpos, _⟩ := hex u₁
      have hle : hs₁ ≤ hstop := by
        by_contra hcon
        have hfalse : R.final (R.run T u₁ hstop).2 = false := hmin₁' hstop (by omega)
        have hcontra : R.final (R.run T u₁ hstop).2 = true := hfin
        rw [hfalse] at hcontra
        exact Bool.noConfusion hcontra
      have hstable := R.run_stable T u₁ hfin₁ (hstop - hs₁)
      rw [Nat.add_sub_of_le hle] at hstable
      rw [← hstable]
      exact hpos
    have hstop₂ : (R.run T u₂ hs₂).1 = u₂ := by
      obtain ⟨hstop, hfin, hpos, _⟩ := hex u₂
      have hle : hs₂ ≤ hstop := by
        by_contra hcon
        have hfalse : R.final (R.run T u₂ hstop).2 = false := hmin₂' hstop (by omega)
        have hcontra : R.final (R.run T u₂ hstop).2 = true := hfin
        rw [hfalse] at hcontra
        exact Bool.noConfusion hcontra
      have hstable := R.run_stable T u₂ hfin₂ (hstop - hs₂)
      rw [Nat.add_sub_of_le hle] at hstable
      rw [← hstable]
      exact hpos
    -- the two runs stop at the same offset after their first visit of the root
    have hle₁ : Nat.find (hvisits u₁) ≤ hs₁ := hle₁'
    have hle₂ : Nat.find (hvisits u₂) ≤ hs₂ := hle₂'
    -- the tail of the first run, from its first visit of the root, is the tail of the
    -- second one
    have htail : R.run T u₁ (Nat.find (hvisits u₁) + (hs₂ - Nat.find (hvisits u₂)))
        = R.run T u₂ hs₂ := by
      have h := hagree (hs₂ - Nat.find (hvisits u₂))
      rw [show Nat.find (hvisits u₂) + (hs₂ - Nat.find (hvisits u₂)) = hs₂ by omega] at h
      exact h
    have hfin' : R.final (R.run T u₁ (Nat.find (hvisits u₁) + (hs₂ - Nat.find (hvisits u₂)))).2
        = true := by
      rw [htail]
      exact hfin₂
    -- the first run is in a final state at the time the second one stops
    have hfin' : R.final (R.run T u₁ (Nat.find (hvisits u₁) + (hs₂ - Nat.find (hvisits u₂)))).2
        = true := by
      rw [htail]
      exact hfin₂
    -- `hs₁` is the first final time of the first run, so it is at most that time
    have hle : hs₁ ≤ Nat.find (hvisits u₁) + (hs₂ - Nat.find (hvisits u₂)) := by
      by_contra hcon
      have hfalse : R.final (R.run T u₁ (Nat.find (hvisits u₁)
          + (hs₂ - Nat.find (hvisits u₂)))).2 = false := hmin₁' _ (by omega)
      rw [hfalse] at hfin'
      exact Bool.noConfusion hfin'
    -- the two runs stop at the same node
    have hpos : (R.run T u₁ hs₁).1 = (R.run T u₂ hs₂).1 := by
      have hs' := R.run_stable T u₁ hfin₁
        ((Nat.find (hvisits u₁) + (hs₂ - Nat.find (hvisits u₂))) - hs₁)
      rw [Nat.add_sub_of_le hle] at hs'
      rw [htail] at hs'
      exact congrArg Prod.fst hs'.symm
    rw [hstop₁, hstop₂] at hpos
    exact hpos
  have hcard := Fintype.card_le_of_injective
    (fun u : V => (R.run T u (Nat.find (hvisits u))).2) hinj
  omega

/-- **Theorem 4.1 in bits.**  A robot whose state set has at most `2 ^ b` elements and that
explores with return every tree of `n` nodes needs at least `⌈log n⌉` bits of memory. -/
theorem theorem4_1_bits {n b : ℕ} {S : Type} [Fintype S] [Fintype V] (R : Robot S)
    (T : PortTree V) (hsize : Fintype.card V = n) (hn : 2 ≤ n) (hb : Fintype.card S ≤ 2 ^ b)
    (hex : ∀ v₀ : V, ExploresWithReturn R T v₀) : Nat.clog 2 n ≤ b := by
  have h1 : n ≤ Fintype.card S := theorem4_1 R T hsize hn hex
  have h2 : n ≤ 2 ^ b := le_trans h1 hb
  exact (Nat.clog_le_iff_le_pow (b := 2) (by omega) (x := n) (y := b)).mpr h2

end MobilityMatters.Papers.Diks2004Tree
