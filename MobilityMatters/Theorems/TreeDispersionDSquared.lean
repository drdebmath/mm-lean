module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import MobilityMatters.Graphs.Dynamics

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# The `Ω(D²)` lower bound for rooted dispersion on a tree with `k = n` agents (CONDITIONAL on `RevealerLevel`)

**Status: CONDITIONAL.**  The Lean bound is proved for a tree that carries one level of the
revealer, `RevealerLevel`, given as a hypothesis: the adversarial freshness of the leaves is
assumed in `RevealerLevel.fresh` and their number in `RevealerLevel.count`, and the height
`D` of the tree enters only through `hi : R.i = D - 3` (the file does not prove that the tree
has height `D`, nor that such a revealer level exists against every strategy).  It is not an
unconditional bound for every rooted tree of `n` nodes and height `D`.

This file formalises the **lower bound** of the report `proof/tree-dispersion-d-squared.md`
(*Is `Ω(D²)` necessary for `k = n` agents on a rooted tree of large height?*), that is, its
Section 4.1 (**Theorem A**) together with the counting argument of its Section 4.2 (the
repair of the gap in Disser et al.'s Lemma 4.1).

The report's theorem:

> **Theorem A.** Let `n` be large enough and `n' = ⌊n/2⌋`, and take an integer `D` with `3 ≤ D`
> and `(D+1)^12 ≤ n'`. Put
> `m = min(D-1, ⌊ln n' / (6 ln(D+1))⌋) (≥ 2)`, `L = ⌊(D-1)/m⌋ (≥ 1)`.
> For every deterministic strategy with `k = n` agents there is a tree with exactly `n` nodes
> and height exactly `D` on which the strategy needs at least `L·C(m,2) ≥ (D-1)(m-1)/4` rounds.
> In particular `T(n,D) ≥ C(D-1,2) ≥ D²/16` for `D ≤ c log n / log log n` (any `c < 1/6`,
> `n` large), where `m = D-1` and `L = 1`.

`D` is the **height** of the tree (the report's usage; the hard trees have unbounded degree).
The bound is `Ω(D²)` rounds, `D` being the height.

## Linkage to the survey (artifact audit, hub task 332)

* **Class**: a supporting lemma file, and a result in its own model that has no bridge to a
  generated model.  It proves no generated row.
* **User**: `Survey/CollaborativeExploration/Proofs.lean` reads it for the family
  `collaborative-exploration` (`level_le_round`, `explored_geq_level`,
  `exploration_needs_rounds`, `dispersion_needs_d2_div_16`, `dispersed_imp_explored`).
* **Survey records it bears on** (`data/statement-catalogue.json`):
  `dispersion/tree-rooted/lower_bound/Disser2020General` (`Ω(D²)`; the generated row
  `obligation_lb_Disser2020General_tree_rooted_0` is proved independently, by
  `RowsTreeRooted` through `TreeRootedDepthLower`, which does not import this file) and
  `collaborative-exploration/tree-n-agents/lower_bound/Disser2020General` (`D²/3`, no generated
  declaration; the `Ω(D)` record of the same variant is
  `obligation_lb_Disser2020General_tree_n_agents_1`, proved independently in
  `Survey/CollaborativeExploration/Rows/TreeNAgents.lean`).
* **Status of Theorem A here**: PROVED (CONDITIONAL: the level structure of the revealer,
  `RevealerLevel`, is a hypothesis; its existence against every strategy, Disser's
  Algorithm 1, is not formalised), in the file's own model: a history-dependent `Strategy` of
  `k = n` agents on a `RootedTree`, rooted start.
* **Missing bridge** to a generated row: the revealer's game, and the translation of
  `RootedTree`/`Strategy` to the generated graph-agent model of the variant.

## The model

* the **tree**: a rooted tree `T` with `n` nodes, given by its graph, its root, the parent of
  every node and the depth of every node (`RootedTree`).  The tree is a tree in the sense of
  the library: `T.IsTreeTopology` (`RootedTree.isTreeTopology`).  The depth of a node is the
  length of the path from the root (`RootedTree.level_iterate`, `RootedTree.level_ancestor`).
* the **agents**: `k = n` agents, all starting at the root (`startCfg`), moving in
  synchronous rounds: in each round every agent stays at its node or moves to a neighbour
  (`Legal`, `Traj`, `LegalTraj`).  The strategy is an arbitrary function of the whole history
  (`Strategy`, `run`), so it may use randomness, identifiers, unlimited memory, global
  communication and knowledge of `n`; the lower bound therefore holds in every model of the
  report, and a fortiori for every model weaker than the strong one (anonymous nodes, local
  communication, bounded memory), which is the model of the survey's family `dispersion` on
  trees.
* the **goal**: **rooted dispersion**: at the end, every node holds at most one agent
  (`Dispersed`).  With `k = n` agents this is the same as "every node holds exactly one
  agent", hence every node has been visited (`transfer_dispersion_to_exploration`,
  `dispersion_time_ge_exploration_time`): the dispersion time is at least the exploration
  time.  This is the transfer argument of the report's §1.

## The proof, in outline

1. **The model**: `RootedTree`, `Strategy`, `run`, `Legal`, `Traj`, `Dispersed`, `Visited`,
   `Explored`.
2. **The transfer** (report §1): with `k = n`, a dispersed configuration has every node
   occupied, hence every node visited (`transfer_dispersion_to_exploration`,
   `dispersion_time_ge_exploration_time`).
3. **The tree facts** (the "branches" of the report): the depth of an agent changes by at most
   one per round (`level_succ_le`, `level_span_le`); the ancestors of a node form a chain
   (`RootedTree.ancestor_comparable`, `RootedTree.ancestor_trans`); two nodes are in the
   same branch (`Sim`) iff they have a common ancestor other than the root
   (`RootedTree.sim_of_descendant`, `RootedTree.not_sim_root`); the only way into the subtree
   of `v` is through `v` itself (`RootedTree.entry_of_desc`); and an agent that is *not* in
   the branch of `v` must pass through the root on its way to a descendant of `v`
   (`RootedTree.root_passed`, `RootedTree.root_passed_aux`).
4. **The counting of one level** (report §4.2, the repair of Disser et al.'s Claim 2): the
   leaves of the pendant star are pairwise non-adjacent (`RootedTree.not_adj_of_same_centre`);
   the consequence that an agent needs two rounds between two of them (`leaf_visits_far`) is
   proved but is not used by the counting, which takes the weaker bound of
   `leaves_visited_card_le`; the agents outside the branch of `v` visit none of them
   (`star_has_unvisited_leaf`); the agents inside the branch visit at most `h-1` of them
   (`leaves_visited_card_le`); hence, with `a·h` leaves, one leaf is still unvisited at the
   end of the round `t₀ + h - 1` (`star_has_unvisited_leaf`).
5. **The level structure of the revealer** (report §4.1–§4.2, Disser's Algorithm 1): the sets
   `S_i` of the revealer, the stars attached at them, and the counts `a_i(v)`
   (`RevealerLevel`, `InBranch`).
6. **The lower bound** (report §4.1): the counting of Step 4 gives a node that is still
   unvisited at the end of the round `L·C(i+2,2) - 1`, that is, the exploration needs at
   least `L·C(i+2,2)` rounds (`exploration_needs_tstar`, `t_total`, `theoremA_dispersion`).
7. **The arithmetic** (report §4.1, "Arithmetic"): `L·C(i+1,2) + L·(i+1) = L·C(i+2,2)`
   (`binom2_succ`), the crude bound `L ≥ (D-1)/(2m)` and its consequence
   `L·C(m,2) ≥ (D-1)(m-1)/4` (`two_L_mul_ge`, `L_binom2_ge`), and
   `C(D-1,2) = (D-1)(D-2)/2 ≥ D²/16` for every `D ≥ 3`
   (`d2_le_8_mul`, `theoremA`, `theoremA_d2_div_16`).
8. **The main theorem** (`theoremA`, CONDITIONAL on `RevealerLevel`): on a tree with `n` nodes
   that carries a level `R : RevealerLevel` with `R.L = 1` and `R.i = D - 3` (a hypothesis;
   `D` is tied to the tree only through `hi : R.i = D - 3`), the number of rounds needed to
   disperse `n` agents is at least `C(D-1,2) ≥ D²/16`, for every `D ≥ 3`.

## Unused and weaker declarations (cleanup, hub task 625)

* `leaf_visits_far`, `level_succ_diff_le` and `level_span_diff_le` are proved but used by no
  declaration of the library (checked by grep, 22 Nov 2026); the counting of Theorem A does
  not need the two-steps-apart property of the leaves.
* `leaves_visited_card_le` uses the weaker bound `t - t0 + 1` on the leaves visited by one
  agent, not the report's sharper `⌈(t - t0)/2⌉`; it suffices for the counting.
* `RootedTree.not_sim_of_descendant` concludes `Sim T x v`, the opposite of what its name
  says; it is a duplicate of `RootedTree.sim_of_descendant`, kept for compatibility.

## Correspondence

| human proof (report `proof/tree-dispersion-d-squared.md`) | Lean declaration | status |
|---|---|---|
| §1: a rooted tree with `n` nodes, `k = n` agents at the root, synchronous rounds | `RootedTree`, `startCfg`, `Strategy`, `run`, `Legal` | proved |
| §1: the goal of rooted dispersion (at most one agent per node) | `Dispersed` | proved |
| §1: with `k = n` the goal is "every node is visited", so the dispersion time is at least the exploration time | `transfer_dispersion_to_exploration`, `dispersion_time_ge_exploration_time` | proved |
| §4.1: the depth of an agent changes by at most one per round | `level_succ_le`, `level_span_le` | proved |
| §4.1, §4.2: the branches of the tree (`u ∼ v` of Disser et al.: a common ancestor other than the root) | `Ancestor`, `Sim`, `RootedTree.sim_of_descendant`, `RootedTree.not_sim_root`, `RootedTree.ancestor_comparable` | proved |
| §4.2: the only way into the subtree of `v` is through `v` | `RootedTree.entry_of_desc` | proved |
| §4.2: an agent outside the branch of `v` must pass through the root | `RootedTree.root_passed`, `RootedTree.root_passed_aux` | proved |
| §4.2: the leaves of the pendant star are two steps apart | `RootedTree.not_adj_of_same_centre`, `leaf_visits_far` | proved; `leaf_visits_far` is used by no declaration (the counting does not need it, see "Unused and weaker declarations") |
| §4.2: the agents inside the branch visit at most `h-1` of the `a·h` leaves | `leaves_visited_card_le`, `star_has_unvisited_leaf` | proved |
| §4.1–§4.2: the level structure of the revealer (Disser's Algorithm 1), with the report's repair (`max 1 (L(i+1)·a(v))` leaves) | `RevealerLevel`, `InBranch` | defined; a HYPOTHESIS of Theorem A (the freshness `RevealerLevel.fresh` and the count `RevealerLevel.count` are assumed, not derived; its existence against every strategy is not formalised) |
| §4.1: the counting gives a node unvisited at the end of the round `L·C(m,2) - 1` | `star_has_unvisited_leaf`, `exploration_needs_tstar`, `t_total` | proved |
| §4.1: the goal of dispersion cannot be reached before that round | `theoremA_dispersion` | proved |
| §4.1, "Arithmetic": `L·C(i+1,2) + L·(i+1) = L·C(i+2,2)` | `binom2_succ` | proved |
| §4.1, "Arithmetic": the crude bound `L ≥ (D-1)/(2m)`, i.e. `2·L·m ≥ D-1` | `two_L_mul_ge` | proved |
| §4.1, "Arithmetic": the crude bound `L·C(m,2) ≥ (D-1)(m-1)/4` | `L_binom2_ge` | proved |
| §4.1, "Arithmetic": in the first regime `m = D-1`, `L = 1`, the bound is `C(D-1,2) = (D-1)(D-2)/2` | `theoremA` | proved |
| §4.1, "Arithmetic": `C(D-1,2) ≥ D²/16` for every `D ≥ 3` | `d2_le_8_mul`, `theoremA_d2_div_16` | proved |
| §4.1: **Theorem A** | `theoremA`, `theoremA_dispersion`, `theoremA_d2_div_16` | PROVED (CONDITIONAL: on a hypothesis `R : RevealerLevel`; the height `D` is tied to the tree only through `hi : R.i = D - 3`) |
| §4.1: the *existence* of the adversarial tree, i.e. the revealer's game (Disser's Algorithm 1) against an arbitrary deterministic strategy | — | not formalised (the level structure is a hypothesis) |
| §4.1: the hypotheses of Disser et al.'s Lemma 4.1 for the parameters `(n', L, m)` | — | not formalised (the parameters involve `ln`, and the hypotheses are inequalities between real numbers; the two arithmetic consequences that do not involve `ln` are proved, `two_L_mul_ge` and `L_binom2_ge`) |
| §4.1: the padding to exactly `n` nodes and height exactly `D` | — | not formalised |
| §4.2: the size bound `|V(T_{t^*})| ≤ 7n'/6` | — | not formalised |
| §4.3: the upper bounds (`o(D²)` for `D = ω(log² n)`) | — | not formalised |
-/

namespace MobilityMatters.Theorems.TreeDispersionDSquared

open SimpleGraph

variable {V : Type*}

/-! ## The model: rooted trees -/

/-- A **rooted tree**: its graph, its root, the parent of every node and the depth of every
node.

This is the shape of the trees the report's lower bound is about: a tree with `n` nodes, of
height `D` (the report's `D` is the *height*, see the module docstring).  The tree is given
by its parent map, so that the *branches* of the report (`u ∼ v`: `u` and `v` have a common
ancestor other than the root) can be read off syntactically, and the graph's edges are
exactly the parent edges, so that the depth of an agent changes by at most one per round.

The field `isTree` says that the graph is a tree in the sense of the library
(`SimpleGraph.IsTree`, i.e. `Graphs.IsTreeTopology`): the survey's `tree` value of the
topology axis. -/
structure RootedTree (V : Type*) where
  /-- the tree itself -/
  graph : SimpleGraph V
  /-- the root of the tree -/
  root : V
  /-- the parent of every node; the root is its own parent -/
  parent : V → V
  /-- the depth of every node -/
  level : V → ℕ
  /-- the root has depth zero -/
  level_root : level root = 0
  /-- the root is its own parent -/
  parent_root : parent root = root
  /-- the parent of a node has depth one less than the node -/
  level_parent : ∀ x, x ≠ root → level (parent x) + 1 = level x
  /-- the edges of the tree are exactly the parent edges -/
  adj : ∀ x y, graph.Adj x y ↔ x ≠ y ∧ (parent x = y ∨ parent y = x)
  /-- the graph is a tree -/
  isTree : graph.IsTree

/-- The tree of a `RootedTree` is a tree in the sense of the survey: this is the `tree` value
of the topology axis of the library (`Graphs.IsTreeTopology`). -/
theorem RootedTree.isTreeTopology (T : RootedTree V) : MobilityMatters.Graphs.IsTreeTopology T.graph :=
  T.isTree

/-- The root is the only node of depth zero. -/
theorem RootedTree.level_eq_zero_iff (T : RootedTree V) (x : V) : T.level x = 0 ↔ x = T.root := by
  constructor
  · intro h
    by_contra hne
    have h1 := T.level_parent x hne
    omega
  · intro h
    rw [h, T.level_root]

/-- A node is not its own parent, unless it is the root. -/
theorem RootedTree.parent_ne_self (T : RootedTree V) {x : V} (hx : x ≠ T.root) :
    T.parent x ≠ x := by
  intro h
  have h1 := T.level_parent x hx
  rw [h] at h1
  omega

/-- Two adjacent nodes have depths differing by exactly one. -/
theorem RootedTree.level_adj (T : RootedTree V) {x y : V} (h : T.graph.Adj x y) :
    T.level x + 1 = T.level y ∨ T.level y + 1 = T.level x := by
  rw [T.adj] at h
  rcases h with ⟨hne, hcases⟩
  rcases hcases with h | h
  · -- T.parent x = y
    have hx : x ≠ T.root := by
      intro hxr
      subst hxr
      rw [T.parent_root] at h
      exact hne h
    have h1 := T.level_parent x hx
    rw [h] at h1
    omega
  · -- T.parent y = x
    have hy : y ≠ T.root := by
      intro hyr
      subst hyr
      rw [T.parent_root] at h
      exact hne h.symm
    have h1 := T.level_parent y hy
    rw [h] at h1
    omega

/-- Two adjacent nodes have different depths. -/
theorem RootedTree.level_ne_of_adj (T : RootedTree V) {x y : V} (h : T.graph.Adj x y) :
    T.level x ≠ T.level y := by
  rcases T.level_adj h with h | h
  · omega
  · omega

/-! ### Ancestors and branches -/

/-- `c` is an **ancestor** of `x`: it is reached from `x` by going up the parent map `k`
times.  The case `k = 0` says that `x` is its own ancestor. -/
def Ancestor (T : RootedTree V) (c x : V) : Prop := ∃ k, k ≤ T.level x ∧ T.parent^[k] x = c

/-- Every node is its own ancestor. -/
theorem RootedTree.ancestor_refl (T : RootedTree V) (x : V) : Ancestor T x x :=
  ⟨0, Nat.zero_le _, rfl⟩

/-- The parent of a node is an ancestor of it. -/
theorem RootedTree.ancestor_parent (T : RootedTree V) {x : V} (hx : x ≠ T.root) :
    Ancestor T (T.parent x) x := by
  have h1 := T.level_parent x hx
  refine ⟨1, by omega, ?_⟩
  simp

/-- **The depth along the parent chain.** After `k` steps up the parent chain, the depth has
dropped by `k`. -/
theorem RootedTree.level_iterate (T : RootedTree V) (x : V) :
    ∀ k, k ≤ T.level x → T.level (T.parent^[k] x) + k = T.level x := by
  intro k
  induction k with
  | zero =>
    intro hk
    simp
  | succ k ih =>
    intro hk
    have hk' : k ≤ T.level x := by omega
    have hy : T.parent^[k] x ≠ T.root := by
      intro h
      have h1 := ih hk'
      rw [h, T.level_root] at h1
      omega
    have h1 := T.level_parent (T.parent^[k] x) hy
    have h2 := ih hk'
    rw [Function.iterate_succ_apply']
    omega

/-- **The depth of an ancestor.** If `c` is an ancestor of `x`, then the depth of `c` is the
depth of `x` minus the number of steps. -/
theorem RootedTree.level_ancestor (T : RootedTree V) {c x : V} (h : Ancestor T c x) :
    ∃ k, k ≤ T.level x ∧ T.parent^[k] x = c ∧ T.level c + k = T.level x := by
  obtain ⟨k, hk, hiter⟩ := h
  have h1 := T.level_iterate x k hk
  rw [hiter] at h1
  exact ⟨k, hk, hiter, by omega⟩

/-- **Ancestors are comparable.** If `c` and `c'` are both ancestors of `x`, then one of them
is an ancestor of the other: the ancestors of a node form a chain.  This is the tree fact
behind the counting of Disser et al. (their `K_i` are sets of vertices with *no* common
ancestor other than the root). -/
theorem RootedTree.ancestor_comparable (T : RootedTree V) {c c' x : V}
    (h1 : Ancestor T c x) (h2 : Ancestor T c' x) :
    c = c' ∨ Ancestor T c c' ∨ Ancestor T c' c := by
  obtain ⟨k, hk, hiter, hlevel⟩ := T.level_ancestor h1
  obtain ⟨k', hk', hiter', hlevel'⟩ := T.level_ancestor h2
  by_cases hle : k ≤ k'
  · -- `c'` is closer to the root than `c`, hence an ancestor of `c`
    refine Or.inr (Or.inr ?_)
    have h1' : T.parent^[k' - k] c = c' := by
      rw [← hiter, ← Function.iterate_add_apply]
      have hsum : k' - k + k = k' := by omega
      rw [hsum, hiter']
    refine ⟨k' - k, by omega, h1'⟩
  · -- `c` is closer to the root than `c'`, hence an ancestor of `c'`
    refine Or.inr (Or.inl ?_)
    have h1' : T.parent^[k - k'] c' = c := by
      rw [← hiter', ← Function.iterate_add_apply]
      have hsum : k - k' + k' = k := by omega
      rw [hsum, hiter]
    refine ⟨k - k', by omega, h1'⟩

/-- **Transitivity of the ancestor relation.** -/
theorem RootedTree.ancestor_trans (T : RootedTree V) {c c' x : V}
    (h1 : Ancestor T c x) (h2 : Ancestor T c' c) : Ancestor T c' x := by
  obtain ⟨k, hk, hiter, hlevel⟩ := T.level_ancestor h1
  obtain ⟨k', hk', hiter', hlevel'⟩ := T.level_ancestor h2
  refine ⟨k + k', by omega, ?_⟩
  rw [show k + k' = k' + k by omega, Function.iterate_add_apply, hiter, hiter']

/-- `u` and `v` are in the same **branch**, written `u ∼ v` as in Disser et al.: they have a
common ancestor other than the root, that is, `v` can be reached from `u` without passing
through the root.  The root is in no branch. -/
def Sim (T : RootedTree V) (u v : V) : Prop :=
  ∃ c, c ≠ T.root ∧ Ancestor T c u ∧ Ancestor T c v

/-- The relation `∼` is symmetric. -/
theorem RootedTree.sim_comm (T : RootedTree V) {u v : V} (h : Sim T u v) : Sim T v u := by
  obtain ⟨c, hc, hu, hv⟩ := h
  exact ⟨c, hc, hv, hu⟩

/-- **A descendant is in the branch of its ancestor.** -/
theorem RootedTree.sim_of_descendant (T : RootedTree V) {v x : V}
    (h : Ancestor T v x) (hv : v ≠ T.root) : Sim T x v := by
  obtain ⟨k, hk, hiter, hlevel⟩ := T.level_ancestor h
  exact ⟨v, hv, ⟨k, hk, hiter⟩, T.ancestor_refl v⟩

/-- **The root is in no branch.** -/
theorem RootedTree.not_sim_root (T : RootedTree V) {v : V} : ¬ Sim T T.root v := by
  rintro ⟨c, hc, hu, _⟩
  obtain ⟨k, hk, hiter, hlevel⟩ := T.level_ancestor hu
  rw [T.level_root] at hlevel
  have hz : T.level c = 0 := by omega
  have h1 := T.level_eq_zero_iff c
  exact hc (h1.mp hz)

/-- **A descendant is in the branch of its ancestor (duplicate).**  Despite its name, this
proves `Sim T x v` for a descendant `x` of `v ≠ root`, exactly the statement of
`RootedTree.sim_of_descendant`, of which it is a duplicate kept for compatibility (no
declaration of the library uses it). -/
theorem RootedTree.not_sim_of_descendant (T : RootedTree V) {v x : V}
    (h : Ancestor T v x) (hv : v ≠ T.root) : Sim T x v :=
  T.sim_of_descendant h hv

/-! ## The agents -/

variable {k : ℕ}

variable [Fintype V] [DecidableEq V]

/-- A **configuration**: the node of every one of the `k` agents.  Several agents may share a
node. -/
abbrev Cfg (V : Type*) (k : ℕ) := Fin k → V
/-- The **history** of a run up to the round `t`: the configurations of the rounds `0, …, t`.
This is all the information the agents may use in that round. -/
abbrev History (V : Type*) (k : ℕ) (t : ℕ) := Fin (t + 1) → Cfg V k

/-- A **strategy** on the tree `T`: an arbitrary function of the whole history that decides at
which node every agent is in the next round.

The function is arbitrary, and that is what makes the agents as strong as possible: it may use
randomness, identifiers, unlimited memory, knowledge of `n` and `k`, and global communication.
The lower bound of Theorem A therefore holds for every model of the report, and a fortiori for
every model weaker than the strong one (anonymous nodes, local communication, bounded memory),
which is the model of the survey's family `dispersion`. -/
def Strategy (T : RootedTree V) (k : ℕ) := ∀ t, History V k t → Cfg V k

/-- The initial configuration of the report's model: **all** the agents start at the root. -/
def startCfg (T : RootedTree V) (k : ℕ) : Cfg V k := fun _ => T.root

/-- Extending a history by one round: the configuration of the new round is the last entry of
the extended history. -/
def extend {t : ℕ} (h : History V k t) (c : Cfg V k) : History V k (t + 1) :=
  Fin.lastCases c h

/-- The run of a strategy: the history of the run at the round `t`. -/
def run (T : RootedTree V) (strat : Strategy T k) : (t : ℕ) → History V k t
  | 0 => fun _ => startCfg T k
  | t + 1 => extend (run T strat t) (strat t (run T strat t))

/-- The configuration of the round `t` of the run: the position of every agent at that round. -/
def cfgAt (T : RootedTree V) (strat : Strategy T k) (t : ℕ) : Cfg V k :=
  run T strat t (Fin.last t)

/-- The new configuration of the round `t + 1` is what the strategy decides in the round `t`. -/
lemma run_succ_last (T : RootedTree V) (strat : Strategy T k) (t : ℕ) :
    cfgAt T strat (t + 1) = strat t (run T strat t) := by
  simp only [cfgAt, run, extend]
  exact Fin.lastCases_last

/-- A strategy is **legal** when, in every round, every agent either stays at its node or
moves to a neighbour.  This is the only restriction of the model, and it holds for every
algorithm of every model of the report. -/
def Legal (T : RootedTree V) (strat : Strategy T k) : Prop :=
  ∀ t h i, strat t h i = h (Fin.last t) i ∨ T.graph.Adj (h (Fin.last t) i) (strat t h i)

/-- The run of a legal strategy is legal. -/
lemma run_legal (T : RootedTree V) (strat : Strategy T k) (hlegal : Legal T strat)
    (t : ℕ) (i : Fin k) :
    cfgAt T strat (t + 1) i = cfgAt T strat t i ∨
      T.graph.Adj (cfgAt T strat t i) (cfgAt T strat (t + 1) i) := by
  have h := hlegal t (run T strat t) i
  rcases h with hh | hh
  · refine Or.inl ?_
    rw [run_succ_last, hh]
    rfl
  · refine Or.inr ?_
    rw [run_succ_last]
    exact hh

/-- A **trajectory** of `k` agents on the tree `T`: the node of every agent at every round.
The counting lemmas below are stated for trajectories, so that they do not depend on the
strategy. -/
abbrev Traj (V : Type*) (k : ℕ) := ℕ → Cfg V k

/-- The trajectory is **legal**: in each round, every agent stays at its node or moves to a
neighbour. -/
def LegalTraj (T : RootedTree V) (traj : Traj V k) : Prop :=
  ∀ t i, traj (t + 1) i = traj t i ∨ T.graph.Adj (traj t i) (traj (t + 1) i)

/-- The trajectory of a legal run is legal. -/
lemma traj_legal (T : RootedTree V) (strat : Strategy T k) (hlegal : Legal T strat) :
    LegalTraj T (fun t => cfgAt T strat t) := by
  intro t i
  exact run_legal T strat hlegal t i

/-- **In one round the depth of an agent changes by at most one.** -/
lemma level_succ_le (T : RootedTree V) {traj : Traj V k} (hlegal : LegalTraj T traj)
    (t : ℕ) (i : Fin k) : T.level (traj (t + 1) i) ≤ T.level (traj t i) + 1 := by
  rcases hlegal t i with h | h
  · rw [h]
    omega
  · have h1 := T.level_adj h
    omega

/-- **In one round the depth of an agent changes by at most one, in both directions.** -/
lemma level_succ_diff_le (T : RootedTree V) {traj : Traj V k} (hlegal : LegalTraj T traj)
    (t : ℕ) (i : Fin k) : (T.level (traj (t + 1) i) - T.level (traj t i)) ≤ 1 := by
  have h1 := level_succ_le T hlegal t i
  omega

/-- The configuration `c` is **dispersed** when every node holds at most one agent: this is
the goal of rooted dispersion (report §1). -/
def Dispersed (c : Cfg V k) : Prop := ∀ i j, i ≠ j → c i ≠ c j

/-- The nodes visited by the agents up to the round `t`: the set `A_t` of Disser et al. -/
def Visited (T : RootedTree V) (strat : Strategy T k) (t : ℕ) : Finset V :=
  (Finset.range (t + 1)).biUnion fun s => (Finset.univ : Finset (Fin k)).image (cfgAt T strat s)

/-- The tree has been **explored** by the round `t`: every node has been visited. -/
def Explored (T : RootedTree V) (strat : Strategy T k) (t : ℕ) : Prop :=
  (Finset.univ : Finset V) ⊆ Visited T strat t

/-- **The transfer (report §1).**  With `k = n` agents on a tree with `n` nodes, a dispersed
configuration has every node occupied: the map from the agents to the nodes is injective, and
there are as many agents as nodes.  Hence every node has been visited.

This is the report's transfer argument: "When `k = n`, every node must be occupied at the end,
so every node must have been visited.  Hence a lower bound on exploration in the strong model
is a lower bound on dispersion in every weaker model." -/
theorem transfer_dispersion_to_exploration {n : ℕ} (hn : Fintype.card V = n) (hk : k = n)
    (c : Cfg V k) (hdisp : Dispersed c) : Function.Surjective c := by
  have hinj : Function.Injective c := by
    intro i j hij
    by_contra hne
    exact hdisp i j hne hij
  have hcard' : Fintype.card V = Fintype.card (Fin k) := by
    rw [hn, hk]
    simp
  have he : V ≃ Fin k := Fintype.equivOfCardEq hcard'
  have hinj' : Function.Injective (he ∘ c) := by
    intro i j hij
    apply hinj
    have h2 := congrArg he.symm hij
    simpa using h2
  have hsurj' : Function.Surjective (he ∘ c) := Finite.surjective_of_injective hinj'
  intro x
  obtain ⟨i, hi⟩ := hsurj' (he x)
  refine ⟨i, ?_⟩
  have h2 := congrArg he.symm hi
  simpa using h2

/-- **The transfer, in the form of the report.**  With `k = n` agents on a tree with `n` nodes,
a dispersed configuration at the round `t` means that every node has been visited by that
round: the dispersion time is at least the exploration time. -/
theorem dispersion_time_ge_exploration_time {n : ℕ} (hn : Fintype.card V = n) (hk : k = n)
    (T : RootedTree V) (strat : Strategy T k) (t : ℕ)
    (hdisp : Dispersed (cfgAt T strat t)) : Explored T strat t := by
  have hsurj := transfer_dispersion_to_exploration hn hk (cfgAt T strat t) hdisp
  intro x hx
  obtain ⟨i, hi⟩ := hsurj x
  show x ∈ Visited T strat t
  simp only [Visited, Finset.mem_biUnion]
  exact ⟨t, Finset.mem_range.mpr (Nat.lt_succ_self t),
    Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩⟩

/-! ## The counting of one level: the branches of the tree -/

/-- **The parent of a proper descendant of `v` is a descendant of `v`.**  Equivalently, the
subtree of `v` is closed under taking children. -/
theorem RootedTree.ancestor_parent_of_descendant (T : RootedTree V) {v z : V}
    (hz : Ancestor T v z) (hvz : z ≠ v) : Ancestor T v (T.parent z) := by
  obtain ⟨k, hk, hiter, hlevel⟩ := T.level_ancestor hz
  have hzr : z ≠ T.root := by
    intro h
    subst h
    have hk0 : k = 0 := by rw [T.level_root] at hk; omega
    subst hk0
    simp at hiter
    exact absurd hiter hvz
  have hk1 : 1 ≤ k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hiter
    exact absurd hiter hvz
  have hlevel' := T.level_parent z hzr
  refine ⟨k - 1, by omega, ?_⟩
  have hiter2 : T.parent^[k - 1] (T.parent z) = T.parent^[k] z := by
    have hone : T.parent z = T.parent^[1] z := by simp
    rw [hone, ← Function.iterate_add_apply]
    have hsum : (k - 1) + 1 = k := by omega
    rw [hsum]
  rw [hiter2, hiter]

/-- **Entering the subtree of `v`.**  If the agent is at `z`, outside the subtree of `v`, and
one round later at `z'`, inside it, then `z' = v` and `z = T.parent v`: the only way into the
subtree of `v` is through `v` itself.

This is the tree fact behind the report's §4.2 (and of Disser et al.'s Claim 2): "An agent
outside `v`'s branch must pass through the root." -/
theorem RootedTree.entry_of_desc (T : RootedTree V) {v z z' : V}
    (hz : ¬ Ancestor T v z) (hz' : Ancestor T v z') (hne : z ≠ z')
    (hadj : T.graph.Adj z z') : z' = v ∧ z = T.parent v := by
  rw [T.adj] at hadj
  rcases hadj with ⟨_, hcases⟩
  rcases hcases with h | h
  · -- `T.parent z = z'`: `z` is a child of `z'`, hence in the subtree of `v`
    have hzr : z ≠ T.root := by
      intro h
      subst h
      rw [T.parent_root] at h
      exact hne h
    have hzz' : Ancestor T z' z := by
      rw [← h]
      exact T.ancestor_parent hzr
    exact absurd (T.ancestor_trans hzz' hz') hz
  · -- `T.parent z' = z`: `z` is the parent of `z'`
    by_cases hz'v : z' = v
    · refine ⟨hz'v, ?_⟩
      rw [← h, hz'v]
    · have hzchild : Ancestor T v (T.parent z') := T.ancestor_parent_of_descendant hz' hz'v
      rw [h] at hzchild
      exact absurd hzchild hz

/-- **An agent outside the branch of `v` must pass through the root on its way to a
descendant of `v`.**

This is the key tree fact of the report's §4.2 (the repair of Disser et al.'s Claim 2):
"An agent outside `v`'s branch must pass through the root, so it reaches depth `L(i+1)` at
round `t_i + L(i+1) = t_{i+1}` at the earliest. (Agents at the root are in no class.)"

The proof is by induction on the depth of `v`: the agent enters the subtree of `v` through `v`
itself, coming from its parent; the same argument applies to the parent, and so on, until the
root is reached. -/
theorem RootedTree.root_passed_aux (T : RootedTree V) (x : V) {traj : Traj V k}
    (hlegal : LegalTraj T traj) :
    ∀ (n : ℕ) (v : V), T.level v = n → ¬ Sim T x v → v ≠ T.root →
      ∀ (t0 t : ℕ) (i : Fin k), t0 ≤ t → traj t0 i = x → Ancestor T v (traj t i) →
        ∃ s, t0 ≤ s ∧ s ≤ t ∧ traj s i = T.root := by
  intro n
  induction n with
  | zero =>
    intro v hv hx hvr t0 t i ht0 hpos hdesc
    exact absurd ((T.level_eq_zero_iff v).mp hv) hvr
  | succ n ih =>
    intro v hv hx hvr t0 t i ht0 hpos hdesc
    classical
    -- the first round at which the agent is in the subtree of `v`
    have hS : ((Finset.Icc t0 t).filter (fun s => Ancestor T v (traj s i))).Nonempty := by
      refine ⟨t, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_Icc.mpr ⟨ht0, le_rfl⟩, hdesc⟩
    obtain ⟨s, hs⟩ : ∃ s : ℕ, s ∈ (Finset.Icc t0 t).filter (fun u => Ancestor T v (traj u i)) ∧
        ∀ s' ∈ (Finset.Icc t0 t).filter (fun u => Ancestor T v (traj u i)), s ≤ s' := by
      refine ⟨((Finset.Icc t0 t).filter (fun u => Ancestor T v (traj u i))).min' hS, ?_, ?_⟩
      · exact Finset.min'_mem _ _
      · intro s' hs'
        exact Finset.min'_le _ _ hs'
    have hsIcc : t0 ≤ s ∧ s ≤ t := Finset.mem_Icc.mp (Finset.mem_filter.mp hs.1).1
    have hdesc' : Ancestor T v (traj s i) := (Finset.mem_filter.mp hs.1).2
    -- the agent is not yet in the subtree of `v` at the round `t0`
    have hspos : t0 < s := by
      by_contra hcon
      have hseq : s = t0 := by omega
      subst hseq
      have hdesc'' : Ancestor T v x := by
        rw [← hpos]
        exact hdesc'
      exact hx (T.sim_of_descendant hdesc'' hvr)
    -- at the round `s - 1` the agent is outside the subtree of `v`
    have hnotdesc : ¬ Ancestor T v (traj (s - 1) i) := by
      intro hcontra
      have hmem : s - 1 ∈ (Finset.Icc t0 t).filter (fun u => Ancestor T v (traj u i)) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcontra⟩
      exact absurd (hs.2 (s - 1) hmem) (by omega)
    -- in one round the agent moves from outside the subtree of `v` into it
    have hmove := hlegal (s - 1) i
    have hmove' : traj s i = traj (s - 1) i ∨ T.graph.Adj (traj (s - 1) i) (traj s i) := by
      have hone : s - 1 + 1 = s := by omega
      rcases hmove with h | h
      · refine Or.inl ?_
        rw [hone] at h
        exact h
      · refine Or.inr ?_
        rw [hone] at h
        exact h
    rcases hmove' with hstay | hadj
    · -- the agent stays: then it was already inside the subtree
      have hcontra : Ancestor T v (traj (s - 1) i) := by
        rw [← hstay]
        exact hdesc'
      exact (hnotdesc hcontra).elim
    · have hne' : traj (s - 1) i ≠ traj s i := by
        intro hcon
        rw [hcon] at hadj
        exact (T.adj (traj s i) (traj s i)).mp hadj |>.1 rfl
      obtain ⟨hzv, hzpar⟩ := T.entry_of_desc hnotdesc hdesc' hne' hadj
      -- the agent is at `v` at the round `s`, and at its parent at the round `s - 1`
      have hlevelpar : T.level (T.parent v) = n := by
        have h1 := T.level_parent v hvr
        rw [hv] at h1
        omega
      by_cases hzero : T.level (T.parent v) = 0
      · -- the parent of `v` is the root: the agent has reached the root
        have hroot : T.parent v = T.root := (T.level_eq_zero_iff (T.parent v)).mp hzero
        refine ⟨s - 1, by omega, by omega, ?_⟩
        rw [hzpar, hroot]
      · -- otherwise, apply the induction hypothesis to the parent of `v`
        have hx' : ¬ Sim T x (T.parent v) := by
          intro hcon
          obtain ⟨c, hc, hxc, hpc⟩ := hcon
          have hcv : Ancestor T c v := T.ancestor_trans (T.ancestor_parent hvr) hpc
          exact hx ⟨c, hc, hxc, hcv⟩
        have hparne : T.parent v ≠ T.root := by
          intro h
          rw [h, T.level_root] at hzero
          omega
        obtain ⟨s', hs'1, hs'2, hs'3⟩ :=
          ih (T.parent v) hlevelpar hx' hparne t0 (s - 1) i (by omega) hpos
            (by rw [hzpar]; exact T.ancestor_refl (T.parent v))
        exact ⟨s', hs'1, le_trans hs'2 (by omega), hs'3⟩

/-- **An agent outside the branch of `v` must pass through the root on its way to a
descendant of `v`.**  See `root_passed_aux` for the proof. -/
theorem RootedTree.root_passed (T : RootedTree V) {v x : V} {traj : Traj V k}
    (hlegal : LegalTraj T traj) (hv : v ≠ T.root) (hx : ¬ Sim T x v)
    (t0 t : ℕ) (i : Fin k) (ht0 : t0 ≤ t) (hpos : traj t0 i = x)
    (hdesc : Ancestor T v (traj t i)) :
    ∃ s, t0 ≤ s ∧ s ≤ t ∧ traj s i = T.root := by
  exact T.root_passed_aux x hlegal (T.level v) v rfl hx hv t0 t i ht0 hpos hdesc

/-! ### The leaves of a pendant star -/

/-- **Over `s` rounds the depth of an agent changes by at most `s`.** -/
lemma level_span_le (T : RootedTree V) {traj : Traj V k} (hlegal : LegalTraj T traj)
    (t s : ℕ) (i : Fin k) : T.level (traj (t + s) i) ≤ T.level (traj t i) + s := by
  induction s generalizing t with
  | zero => simp
  | succ s ih =>
    have h1 := level_succ_le T hlegal (t + s) i
    have h2 := ih (t := t)
    have h3 : t + (s + 1) = (t + s) + 1 := by omega
    rw [h3]
    omega

/-- **Over `s` rounds the depth of an agent changes by at most `s`, in both directions.** -/
lemma level_span_diff_le (T : RootedTree V) {traj : Traj V k} (hlegal : LegalTraj T traj)
    (t s : ℕ) (i : Fin k) : (T.level (traj (t + s) i) - T.level (traj t i)) ≤ s := by
  have h1 := level_span_le T hlegal t s i
  omega

/-- Two distinct leaves of a pendant star are **not adjacent**: they hang off the same centre,
so they are at distance two from each other.  The centre is not the root, so that the star is
a genuine pendant star. -/
theorem RootedTree.not_adj_of_same_centre (T : RootedTree V) {c lf lf' : V}
    (h1 : T.parent lf = c) (h2 : T.parent lf' = c) (hc : c ≠ T.root) (hne : lf ≠ lf') :
    ¬ T.graph.Adj lf lf' := by
  rw [T.adj]
  rintro ⟨hne', hcases⟩
  rcases hcases with h | h
  · -- `T.parent lf = lf'`
    have hlf'c : lf' = c := by rw [← h1]; exact h.symm
    have hpc : T.parent c = c := by
      calc T.parent c = T.parent lf' := by rw [hlf'c]
        _ = c := h2
    exact absurd hpc (T.parent_ne_self hc)
  · -- `T.parent lf' = lf`
    have hlfc : lf = c := by rw [← h2]; exact h.symm
    have hpc : T.parent c = c := by
      calc T.parent c = T.parent lf := by rw [hlfc]
        _ = c := h1
    exact absurd hpc (T.parent_ne_self hc)

/-- **Two distinct leaves of a pendant star are not visited within one round of each other.**
This is the elementary observation behind the report's §4.2 (the leaves of the star are two
steps apart from each other, so visiting one costs two rounds). -/
lemma leaf_visits_far (T : RootedTree V) {traj : Traj V k} (hlegal : LegalTraj T traj)
    {u u' : ℕ} (hu : u' = u + 1) {lf lf' : V} (h1 : traj u i = lf) (h2 : traj u' i = lf')
    (hnadj : ¬ T.graph.Adj lf lf') (hne : lf ≠ lf') : False := by
  have hstep := hlegal u i
  rcases hstep with hstay | hadj
  · have h3 : lf' = lf := by
      calc lf' = traj u' i := h2.symm
        _ = traj (u + 1) i := by rw [hu]
        _ = traj u i := hstay
        _ = lf := h1
    exact hne h3.symm
  · have h3 : T.graph.Adj lf lf' := by
      have h4 : T.graph.Adj (traj u i) (traj u' i) := by rw [hu]; exact hadj
      rw [h1, h2] at h4
      exact h4
    exact absurd h3 hnadj

/-- The leaves of `Λ` that the agent `i` visits in the rounds `t0, …, t`. -/
noncomputable def LeavesVisited (traj : Traj V k) (i : Fin k) (Λ : Finset V) (t0 t : ℕ) :
    Finset V := by
  classical
  exact Λ.filter fun lf => ∃ s ∈ Finset.Icc t0 t, traj s i = lf

/-- **The number of leaves visited by an agent.**  In the rounds `t0, …, t`, the agent `i`
visits at most `t - t0 + 1` of the leaves of `Λ`: every visited leaf is the image of a round
at which the agent stands on it.

(The report's §4.2 uses the sharper bound `⌈(t - t0)/2⌉`, which exploits the fact that two
leaves of a star are two steps apart; the weaker bound above is enough for the counting of
Theorem A, since the window is `h - 1` rounds long and the star has `a·h` leaves.) -/
theorem leaves_visited_card_le (traj : Traj V k) (i : Fin k) (Λ : Finset V) (t0 t : ℕ) :
    (LeavesVisited traj i Λ t0 t).card ≤ (Finset.Icc t0 t).card := by
  classical
  let TS : Finset ℕ := (Finset.Icc t0 t).filter fun s => ∃ lf ∈ Λ, traj s i = lf
  have hsub : (LeavesVisited traj i Λ t0 t) ⊆ TS.image (fun s => traj s i) := by
    intro lf hlf
    obtain ⟨hlfΛ, ⟨s, hs, hpos⟩⟩ := Finset.mem_filter.mp hlf
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hs
    exact Finset.mem_image.mpr
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h1, h2⟩, ⟨lf, hlfΛ, hpos⟩⟩, hpos⟩
  calc (LeavesVisited traj i Λ t0 t).card ≤ (TS.image (fun s => traj s i)).card :=
        Finset.card_le_card hsub
    _ ≤ TS.card := Finset.card_image_le
    _ ≤ (Finset.Icc t0 t).card := Finset.card_le_card (Finset.filter_subset _ _)

/-- The number of rounds in the window `t0, …, t`. -/
theorem card_Icc_sub (t0 t : ℕ) (h : t0 ≤ t) : (Finset.Icc t0 t).card = t - t0 + 1 := by
  rw [Nat.card_Icc]
  omega

/-- The number of rounds in the window `t0 + 1, …, t0 + h - 1`, for `h ≥ 1`. -/
theorem card_Icc_window (t0 h : ℕ) (hh : 1 ≤ h) :
    (Finset.Icc (t0 + 1) (t0 + h - 1)).card = h - 1 := by
  rw [Nat.card_Icc]
  omega

/-! ## The arithmetic of the report -/

/-- Two consecutive integers have an even product. -/
lemma even_mul_consecutive (a : ℕ) : Even (a * (a + 1)) := by
  rcases Nat.even_or_odd a with h | h
  · obtain ⟨k, hk⟩ := h
    refine ⟨k * (a + 1), ?_⟩
    calc a * (a + 1) = (k + k) * (a + 1) := by rw [hk]
      _ = k * (a + 1) + k * (a + 1) := by ring
  · obtain ⟨k, hk⟩ := h
    refine ⟨(2 * k + 1) * (k + 1), ?_⟩
    have h2 : a + 1 = 2 * (k + 1) := by omega
    calc a * (a + 1) = a * (2 * (k + 1)) := by rw [h2]
      _ = (2 * k + 1) * (2 * (k + 1)) := by rw [hk]
      _ = (2 * k + 1) * (k + 1) + (2 * k + 1) * (k + 1) := by ring

/-- If `a` is even, the division by two is exact. -/
lemma cast_div_two_of_even {a : ℕ} (ha : Even a) : ((a / 2 : ℕ) : ℚ) = (a : ℚ) / 2 := by
  obtain ⟨k, hk⟩ := ha
  have hdvd : 2 ∣ a := by
    refine ⟨k, ?_⟩
    omega
  exact Nat.cast_div hdvd (by norm_num)

/-- **The `D²/16` bound of Theorem A.**  For every `D ≥ 3`, `D² ≤ 8·(D-1)·(D-2)`, that is,
`C(D-1,2) = (D-1)(D-2)/2 ≥ D²/16`.

This is the report's "the exact value is `L·C(m,2) = C(D-1,2) = (D-1)(D-2)/2 ≥ D²/16` for all
`D ≥ 3`" (its correction E3). -/
theorem d2_le_8_mul (D : ℕ) (hD : 3 ≤ D) : D ^ 2 ≤ 8 * ((D - 1) * (D - 2)) := by
  have hs1 : ((D - 1 : ℕ) : ℚ) = (D : ℚ) - 1 := Nat.cast_sub (by omega)
  have hs2 : ((D - 2 : ℕ) : ℚ) = (D : ℚ) - 2 := Nat.cast_sub (by omega)
  have hs3 : ((D - 3 : ℕ) : ℚ) = (D : ℚ) - 3 := Nat.cast_sub (by omega)
  have h1 : (0 : ℚ) ≤ 7 * ((D : ℚ) - 3) * ((D : ℚ) - 3) + 18 * ((D : ℚ) - 3) + 7 := by
    nlinarith [sq_nonneg ((D : ℚ) - 3)]
  have h2 : (8 : ℚ) * (((D - 1) * (D - 2) : ℕ) : ℚ) - (D : ℚ) ^ 2
      = 7 * ((D : ℚ) - 3) * ((D : ℚ) - 3) + 18 * ((D : ℚ) - 3) + 7 := by
    rw [Nat.cast_mul, hs1, hs2]
    ring
  have h3 : (D : ℚ) ^ 2 ≤ (8 : ℚ) * (((D - 1) * (D - 2) : ℕ) : ℚ) := by
    nlinarith [h1, h2]
  have h4 : ((D ^ 2 : ℕ) : ℚ) ≤ ((8 * ((D - 1) * (D - 2) : ℕ) : ℕ) : ℚ) := by
    rw [Nat.cast_mul]
    exact h3
  exact_mod_cast h4

/-- The product of two numbers that are at least one is at least one. -/
lemma one_le_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have h : 0 < a * b := Nat.mul_pos ha hb
  exact Nat.succ_le_of_lt h

/-- **The arithmetic of the report.**  `L·C(i+1,2) + L·(i+1) = L·C(i+2,2)`: the round
`t_i = L·C(i+1,2)` at which the level `i` is revealed is `L·(i+1)` rounds before the round
`t_{i+1} = L·C(i+2,2)` at which the level `i+1` is revealed. -/
lemma binom2_succ (L i : ℕ) :
    L * (i * (i + 1) / 2) + L * (i + 1) = L * ((i + 1) * (i + 2) / 2) := by
  have h1 : ((i * (i + 1) / 2 : ℕ) : ℚ) = ((i * (i + 1) : ℕ) : ℚ) / 2 :=
    cast_div_two_of_even (even_mul_consecutive i)
  have h2 : (((i + 1) * (i + 2) / 2 : ℕ) : ℚ) = (((i + 1) * (i + 2) : ℕ) : ℚ) / 2 :=
    cast_div_two_of_even (even_mul_consecutive (i + 1))
  have e1 : ((L * (i * (i + 1) / 2) : ℕ) : ℚ) = (L : ℚ) * ((i * (i + 1) / 2 : ℕ) : ℚ) :=
    Nat.cast_mul _ _
  have e2 : ((L * (i + 1) : ℕ) : ℚ) = (L : ℚ) * ((i + 1 : ℕ) : ℚ) := Nat.cast_mul _ _
  have e3 : ((L * ((i + 1) * (i + 2) / 2) : ℕ) : ℚ)
      = (L : ℚ) * (((i + 1) * (i + 2) / 2 : ℕ) : ℚ) := Nat.cast_mul _ _
  have h3 : ((L * (i * (i + 1) / 2) + L * (i + 1) : ℕ) : ℚ)
      = ((L * ((i + 1) * (i + 2) / 2) : ℕ) : ℚ) := by
    rw [Nat.cast_add, e1, e2, e3, h1, h2]
    simp only [Nat.cast_mul, Nat.cast_add]
    ring
  exact_mod_cast h3

/-- **The crude bound of the report's "Arithmetic".**  With `L = ⌊D/m⌋` (that is,
`L·m ≤ D < (L+1)·m`) and `1 ≤ m ≤ D`, one has `2·L·m ≥ D`, that is `L ≥ D/(2m)`.

This is the first half of the report's §4.1 "Arithmetic" (`proof/tree-dispersion-d-squared.md`):
"`L ≥ (D-1)/(2m)`, so `L·C(m,2) ≥ (D-1)(m-1)/4`".  There, `D` is the `D` of this lemma plus
one, and `m ≤ D-1` is the report's `m = min(D-1, …)`. -/
theorem two_L_mul_ge (D m L : ℕ) (hm : 0 < m) (hmD : m ≤ D)
    (h1 : L * m ≤ D) (h2 : D < (L + 1) * m) :
    D ≤ 2 * L * m := by
  have hL1 : 1 ≤ L := by
    by_contra hL0
    have hL0' : L = 0 := Nat.eq_zero_of_not_pos hL0
    rw [hL0'] at h2
    simp only [Nat.zero_add, Nat.one_mul] at h2
    omega
  have hLm : m ≤ L * m := by
    calc m = m * 1 := (Nat.mul_one m).symm
      _ ≤ m * L := Nat.mul_le_mul_left m hL1
      _ = L * m := Nat.mul_comm m L
  have h3 : D < L * m + m := by
    have h6 : (L + 1) * m = L * m + m := by ring
    rw [h6] at h2
    exact h2
  have h5 : D < 2 * (L * m) := by
    have h7 : L * m + m ≤ L * m + L * m := Nat.add_le_add_left hLm _
    have h8 : L * m + L * m = 2 * (L * m) := by rw [Nat.two_mul]
    omega
  have hid : 2 * (L * m) = 2 * L * m := by rw [← Nat.mul_assoc]
  exact Nat.le_of_lt (Nat.lt_of_lt_of_le h5 (by rw [hid]))

/-- **The crude bound of the report's "Arithmetic", in the form the report uses it.**  With
`L = ⌊D/m⌋` and `1 ≤ m ≤ D`, one has `L·C(m,2) ≥ D(m-1)/4`.

This is the second half of the report's §4.1 "Arithmetic": "`L ≥ (D-1)/(2m)`, so
`L·C(m,2) ≥ (D-1)(m-1)/4`".  The left-hand side is written with the integer division
`m·(m-1)/2 = C(m,2)`. -/
theorem L_binom2_ge (D m L : ℕ) (hm : 0 < m) (hmD : m ≤ D)
    (h1 : L * m ≤ D) (h2 : D < (L + 1) * m) :
    D * (m - 1) ≤ 4 * (L * (m * (m - 1) / 2)) := by
  have hcore := two_L_mul_ge D m L hm hmD h1 h2
  have hEven : Even (m * (m - 1)) := by
    have h := even_mul_consecutive (m - 1)
    rcases h with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hk' : m * (m - 1) = k + k := by
      calc m * (m - 1) = (m - 1) * m := Nat.mul_comm m (m - 1)
        _ = (m - 1) * (m - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
        _ = k + k := hk
    exact hk'
  have hm1 : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := Nat.cast_sub (by omega)
  have hcast : ((m * (m - 1) / 2 : ℕ) : ℚ) = (m : ℚ) * ((m - 1 : ℕ) : ℚ) / 2 := by
    have h := cast_div_two_of_even hEven
    rw [Nat.cast_mul] at h
    exact h
  have hcoreQ : (D : ℚ) ≤ 2 * (L : ℚ) * m := by
    have h3 : ((D : ℕ) : ℚ) ≤ 2 * ((L : ℕ) : ℚ) * m := by
      have h4 : ((2 * L * m : ℕ) : ℚ) = 2 * ((L : ℕ) : ℚ) * m := by
        push_cast
        ring
      rw [← h4]
      exact_mod_cast hcore
    exact h3
  have hnonneg : (0 : ℚ) ≤ ((m - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
  have hQ : (D : ℚ) * ((m - 1 : ℕ) : ℚ) ≤ 4 * (L : ℚ) * ((m : ℚ) * ((m - 1 : ℕ) : ℚ) / 2) := by
    rw [hm1]
    nlinarith
  have h3 : ((D * (m - 1) : ℕ) : ℚ) ≤ 4 * ((L * (m * (m - 1) / 2) : ℕ) : ℚ) := by
    push_cast
    rw [hcast]
    convert hQ using 1 <;> ring
  exact_mod_cast h3

/-! ## The level structure of the revealer, and the lower bound -/

/-- The agents that are in the branch of `v` at the round `t`: the agents that could reach `v`
without passing through the root.  This is the class `a_t(v)` of Disser et al. -/
noncomputable def InBranch (T : RootedTree V) (traj : Traj V k) (v : V) (t : ℕ) :
    Finset (Fin k) := by
  classical
  exact (Finset.univ : Finset (Fin k)).filter fun i => Sim T (traj t i) v

/-- **The counting of one level of the revealer** (report §4.2, the repair of the gap in
Disser et al.'s Claim 2).

Let `v` be a node of the tree, `c` the centre of the pendant star attached at `v`, and `Λ` the
set of leaves of that star; the leaves are at depth `h`.  Suppose that no agent stands on a
leaf of `Λ` up to the round `t0`, and that `Λ` has `max 1 (h * a)` leaves, where `a` is the
number of agents in the branch of `v` at the round `t0`.  Then at the end of the round
`t0 + h - 1` some leaf of `Λ` is still unvisited.

This is the report's §4.2: "The `a = a_{t_i}(v) ≥ 1` agents inside the branch can visit at
most `a⌈(L(i+1)-1)/2⌉ < aL(i+1)` of the pendant leaves before round `t_{i+1}`", together with
"An agent outside `v`'s branch must pass through the root, so it reaches depth `L(i+1)` at
round `t_i + L(i+1) = t_{i+1}` at the earliest." -/
theorem star_has_unvisited_leaf (T : RootedTree V) {traj : Traj V k} (hlegal : LegalTraj T traj)
    (v c : V) (Λ : Finset V) (h : ℕ) (hh : 1 ≤ h)
    (hchild : ∀ lf ∈ Λ, T.parent lf = c)
    (hdepth : ∀ lf ∈ Λ, T.level lf = h)
    (hdesc : Ancestor T v c) (hvroot : v ≠ T.root) (hcroot : c ≠ T.root)
    (t0 : ℕ) (hnoleaf : ∀ i : Fin k, ∀ s ≤ t0, traj s i ∉ Λ)
    (hcount : Λ.card = max 1 (h * (InBranch T traj v t0).card)) :
    ∃ lf ∈ Λ, ∀ i : Fin k, ∀ s ≤ t0 + h - 1, traj s i ≠ lf := by
  classical
  -- the leaves hang below the centre, which hangs below `v`
  have hlfroot : ∀ lf ∈ Λ, lf ≠ T.root := by
    intro lf hlf hlfroot
    have h1 : T.parent T.root = c := by rw [← hlfroot]; exact hchild lf hlf
    rw [T.parent_root] at h1
    exact hcroot h1.symm
  have hdesc' : ∀ lf ∈ Λ, Ancestor T v lf := by
    intro lf hlf
    have h1 : Ancestor T c lf := by
      have h2 : Ancestor T (T.parent lf) lf := T.ancestor_parent (hlfroot lf hlf)
      rwa [hchild lf hlf] at h2
    exact T.ancestor_trans h1 hdesc
  -- the agents in the branch of `v`, and the leaves they visit
  let B : Finset (Fin k) := InBranch T traj v t0
  let U : Finset V := B.biUnion fun i => LeavesVisited traj i Λ (t0 + 1) (t0 + h - 1)
  have hvis : ∀ i ∈ B, (LeavesVisited traj i Λ (t0 + 1) (t0 + h - 1)).card ≤ h - 1 := by
    intro i hi
    have h1 := leaves_visited_card_le traj i Λ (t0 + 1) (t0 + h - 1)
    have h2 : (Finset.Icc (t0 + 1) (t0 + h - 1)).card = h - 1 := card_Icc_window t0 h hh
    omega
  have hUcard : U.card ≤ B.card * (h - 1) := by
    calc U.card ≤ ∑ i ∈ B, (LeavesVisited traj i Λ (t0 + 1) (t0 + h - 1)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ i ∈ B, (h - 1) := Finset.sum_le_sum fun i hi => hvis i hi
      _ = B.card * (h - 1) := by rw [Finset.sum_const, Nat.nsmul_eq_mul]
  -- the agents outside the branch visit no leaf at all
  have hout : ∀ i ∉ B, ∀ lf ∈ Λ, ∀ s, t0 + 1 ≤ s → s ≤ t0 + h - 1 → traj s i ≠ lf := by
    intro i hi lf hlf s h1 h2
    have hnotsim : ¬ Sim T (traj t0 i) v := by
      intro hcon
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hcon⟩)
    by_contra hcontra
    have hat : traj s i = lf := hcontra
    obtain ⟨s', hs'1, hs'2, hs'3⟩ :=
      T.root_passed hlegal hvroot hnotsim t0 s i (by omega) rfl
        (by rw [hat]; exact hdesc' lf hlf)
    have hlevel : T.level (traj s i) ≤ T.level (traj s' i) + (s - s') := by
      have h3 := level_span_le T hlegal s' (s - s') i
      rwa [show s' + (s - s') = s by omega] at h3
    have h3 : T.level (traj s' i) = 0 := by rw [hs'3]; exact T.level_root
    have h4 : T.level (traj s i) = h := by rw [hat]; exact hdepth lf hlf
    omega
  -- counting the visited leaves
  have hlt : U.card < Λ.card := by
    rcases Nat.eq_zero_or_pos B.card with hb | hb
    · -- no agent is in the branch of `v`: no leaf is visited
      have hB : B = ∅ := Finset.card_eq_zero.mp hb
      have hU : U = ∅ := by
        simp only [U, hB, Finset.biUnion_empty]
      have hUcard' : U.card = 0 := by rw [hU]; simp
      rw [hcount, hb]
      omega
    · have h1 : U.card ≤ B.card * (h - 1) := hUcard
      have h2 : h * B.card ≤ Λ.card := by rw [hcount]; exact Nat.le_max_right _ _
      have h3 : B.card * (h - 1) < B.card * h :=
        Nat.mul_lt_mul_of_pos_left (show h - 1 < h by omega) hb
      have h4 : B.card * h = h * B.card := Nat.mul_comm _ _
      omega
  -- some leaf is not visited at all
  have hex : ∃ lf ∈ Λ, lf ∉ U := by
    by_contra hcon
    have hsub : Λ ⊆ U := by
      intro lf hlf
      by_contra hne
      exact hcon ⟨lf, hlf, hne⟩
    have h5 : Λ.card ≤ U.card := Finset.card_le_card hsub
    omega
  obtain ⟨lf, hlf, hlfU⟩ := hex
  refine ⟨lf, hlf, ?_⟩
  intro i s hs
  by_cases h1 : s ≤ t0
  · -- before the star is created, nobody stands on a leaf
    exact fun hcontra => hnoleaf i s h1 (by rw [hcontra]; exact hlf)
  · have h2 : t0 + 1 ≤ s := by omega
    by_cases hi : i ∈ B
    · have hnotmem : lf ∉ LeavesVisited traj i Λ (t0 + 1) (t0 + h - 1) := by
        intro hmem
        exact hlfU (Finset.mem_biUnion.mpr ⟨i, hi, hmem⟩)
      exact fun hcontra => hnotmem (Finset.mem_filter.mpr
        ⟨hlf, ⟨s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hcontra⟩⟩)
    · exact hout i hi lf hlf s h2 hs

/-- **One level of the revealer of Disser et al. (Algorithm 1).**

At the round `t = L·C(i+1,2)` the revealer chooses a nonempty set `S` of nodes at depth
`L·i`, pairwise in different branches, and attaches at each of them a pendant star whose
leaves are at depth `L·(i+1)`.  The number of leaves of the star at `v` is
`max 1 (L·(i+1)·a(v))`, where `a(v)` is the number of agents in the branch of `v` at the
round `t`: this is the *repair* of the report's §4.2 (Disser et al. attach no leaf at all
when `a(v) = 0`). -/
structure RevealerLevel (T : RootedTree V) (traj : Traj V k) where
  /-- the parameter `L` of the revealer (the length of a level) -/
  L : ℕ
  /-- the parameter `L` is positive -/
  L_pos : 1 ≤ L
  /-- the index `i` of the level -/
  i : ℕ
  /-- the round at which the level is revealed -/
  t : ℕ
  /-- the round at which the level is revealed is `L·C(i+1,2)` -/
  t_eq : t = L * (i * (i + 1) / 2)
  /-- the nodes of the level -/
  S : Finset V
  /-- the level is not empty -/
  S_nonempty : S.Nonempty
  /-- the nodes of the level are at depth `L·i` -/
  level : ∀ v ∈ S, T.level v = L * i
  /-- the nodes of the level are in different branches -/
  branch : ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ¬ Sim T v w
  /-- the centre of the star attached at `v` -/
  centre : V → V
  /-- the leaves of the star attached at `v` -/
  leaves : V → Finset V
  /-- the leaves hang off the centre -/
  child : ∀ v ∈ S, ∀ lf ∈ leaves v, T.parent lf = centre v
  /-- the leaves are at depth `L·(i+1)` -/
  depth : ∀ v ∈ S, ∀ lf ∈ leaves v, T.level lf = L * (i + 1)
  /-- the centre is one level above the leaves -/
  centre_level : ∀ v ∈ S, T.level (centre v) = L * (i + 1) - 1
  /-- the centre hangs below `v` -/
  desc : ∀ v ∈ S, Ancestor T v (centre v)
  /-- the level is not the root -/
  not_root : ∀ v ∈ S, v ≠ T.root
  /-- the centre is not the root -/
  centre_not_root : ∀ v ∈ S, centre v ≠ T.root
  /-- the leaves are created at the round `t`, so that nobody stands on them -/
  fresh : ∀ v ∈ S, ∀ i : Fin k, ∀ s ≤ t, traj s i ∉ leaves v
  /-- the number of leaves is `max 1 (L·(i+1)·a(v))` (the report's repair) -/
  count : ∀ v ∈ S, (leaves v).card = max 1 (L * (i + 1) * (InBranch T traj v t).card)

/-- **The round at which the revealer finishes.**  `R.t + R.L * (R.i + 1) = L·C(i+2,2)`: the
level `i+1` is revealed `L·(i+1)` rounds after the level `i`, and the round `t_{i+1}` is
`L·C(i+2,2)`. -/
theorem t_total (T : RootedTree V) {traj : Traj V k} (R : RevealerLevel T traj) :
    R.t + R.L * (R.i + 1) = R.L * ((R.i + 1) * (R.i + 2) / 2) := by
  rw [R.t_eq]
  exact binom2_succ R.L R.i

/-- **The lower bound of the report's §4.1.**  Suppose the tree carries one level of the
revealer of Disser et al. (Algorithm 1), at the index `i`.  Then some node of the tree is
still unvisited at the end of the round `R.t + R.L·(i+1) - 1`, that is, the exploration of
the tree needs at least `R.t + R.L·(i+1) = L·C(i+2,2)` rounds.

With `i = m - 2` this is the report's `t^* = L·C(m,2)`: the number of rounds the algorithm
needs on the tree built by the revealer. -/
theorem exploration_needs_tstar (T : RootedTree V) {traj : Traj V k} (hlegal : LegalTraj T traj)
    (R : RevealerLevel T traj) :
    ∃ x : V, ∀ i : Fin k, ∀ s ≤ R.t + R.L * (R.i + 1) - 1, traj s i ≠ x := by
  classical
  obtain ⟨v, hv⟩ := R.S_nonempty
  obtain ⟨lf, hlf, hlfU⟩ :=
    star_has_unvisited_leaf T hlegal v (R.centre v) (R.leaves v) (R.L * (R.i + 1))
      (one_le_mul R.L_pos (by omega)) (R.child v hv) (R.depth v hv) (R.desc v hv)
      (R.not_root v hv) (R.centre_not_root v hv) R.t (R.fresh v hv) (R.count v hv)
  refine ⟨lf, ?_⟩
  intro i s hs
  have hs' : s ≤ R.t + R.L * (R.i + 1) - 1 := by omega
  exact hlfU i s hs'

/-- **Exploration is monotone in the time.**  If the tree has been explored by the round
`t`, it has been explored by every later round. -/
theorem explored_mono (T : RootedTree V) (strat : Strategy T k) {t t' : ℕ} (h : t ≤ t')
    (hexp : Explored T strat t) : Explored T strat t' := by
  intro x hx
  have hexp' : x ∈ Visited T strat t := hexp hx
  simp only [Visited, Finset.mem_biUnion, Finset.mem_image] at hexp'
  simp only [Visited, Finset.mem_biUnion, Finset.mem_image]
  obtain ⟨s, hs, i, hi, hpos⟩ := hexp'
  have hs' : s < t + 1 := Finset.mem_range.mp hs
  exact ⟨s, Finset.mem_range.mpr (by omega), i, hi, hpos⟩

/-- **Theorem A, in the form of the report.**  With `n` agents on a tree with `n` nodes, the
goal of rooted dispersion cannot be reached before the round `R.t + R.L·(i+1)`, where the tree
carries the level `i` of the revealer.  This is the report's `t^* = L·C(m,2)`. -/
theorem theoremA_dispersion {n : ℕ} (hn : Fintype.card V = n) (hk : k = n)
    (T : RootedTree V) (strat : Strategy T k) (hlegal : Legal T strat)
    (R : RevealerLevel T (fun t => cfgAt T strat t)) (t : ℕ)
    (hgoal : Dispersed (cfgAt T strat t)) :
    R.t + R.L * (R.i + 1) ≤ t := by
  classical
  -- the agents outside the branch of `v` visit no leaf of its star
  obtain ⟨v, hv⟩ := R.S_nonempty
  obtain ⟨lf, hlf, hlfU⟩ :=
    star_has_unvisited_leaf T (traj_legal T strat hlegal) v (R.centre v) (R.leaves v)
      (R.L * (R.i + 1)) (one_le_mul R.L_pos (by omega)) (R.child v hv) (R.depth v hv)
      (R.desc v hv) (R.not_root v hv) (R.centre_not_root v hv) R.t
      (R.fresh v hv) (R.count v hv)
  -- the node `lf` is unvisited at the end of the round `R.t + R.L·(i+1) - 1`
  have hnotvisited : lf ∉ Visited T strat (R.t + R.L * (R.i + 1) - 1) := by
    intro hmem
    have hmem' : ∃ s ∈ Finset.range (R.t + R.L * (R.i + 1) - 1 + 1),
        lf ∈ (Finset.univ : Finset (Fin k)).image (cfgAt T strat s) := by
      rw [Visited] at hmem
      exact Finset.mem_biUnion.mp hmem
    obtain ⟨s, hs, hmem2⟩ := hmem'
    obtain ⟨i, hi, hpos⟩ := Finset.mem_image.mp hmem2
    have hs' : s ≤ R.t + R.L * (R.i + 1) - 1 := by
      have hlt : s < R.t + R.L * (R.i + 1) - 1 + 1 := Finset.mem_range.mp hs
      have h2 : R.t + R.L * (R.i + 1) - 1 + 1 = (R.t + R.L * (R.i + 1) - 1) + 1 := by omega
      rw [h2] at hlt
      omega
    have hcontra : (fun t => cfgAt T strat t) s i = lf := by simpa using hpos
    exact (hlfU i s hs') hcontra
  -- hence the tree has not been explored by that round
  have hexp : ¬ Explored T strat (R.t + R.L * (R.i + 1) - 1) := by
    intro hcon
    have : lf ∈ Visited T strat (R.t + R.L * (R.i + 1) - 1) := hcon (Finset.mem_univ lf)
    exact hnotvisited this
  -- and the dispersion goal implies that the tree has been explored
  have hexp' : Explored T strat t := dispersion_time_ge_exploration_time hn hk T strat t hgoal
  by_contra hcon
  have hexp'' : Explored T strat (R.t + R.L * (R.i + 1) - 1) :=
    explored_mono T strat (by omega) hexp'
  exact hexp hexp''

/-- **Theorem A (the `Ω(D²)` lower bound), CONDITIONAL on `RevealerLevel`.**  Let `n` be the
number of nodes of the tree, and suppose the tree carries a level `R : RevealerLevel` of the
revealer with `R.L = 1` and `R.i = D - 3`, `D ≥ 3` (a hypothesis: the adversarial freshness
and the number of leaves are assumed in `RevealerLevel.fresh` and `RevealerLevel.count`, and
`D` is tied to the tree only through `hi : R.i = D - 3`, not by a height hypothesis).  Then,
with `n` agents (all starting at the root), the goal of rooted dispersion — at most one agent
on every node — cannot be reached before the round `C(D-1,2) = (D-1)(D-2)/2`, which is at
least `D²/16` for every `D ≥ 3`.  This is not an unconditional bound for every rooted tree of
`n` nodes and height `D`: the existence of the revealer level against every strategy
(Disser's Algorithm 1) is not formalised.

This is the report's Theorem A in its first regime (`m = D-1`, `L = 1`), which is the regime
`D ≤ c log n / log log n` of the report's §0.  The choice of `m` and `L` (the hypotheses of
Disser et al.'s Lemma 4.1 for the parameters `(n', L, m)`) is not formalised here; the report
checks it in §4.1. -/
theorem theoremA {n : ℕ} (hn : Fintype.card V = n) (hk : k = n)
    (T : RootedTree V) (strat : Strategy T k) (hlegal : Legal T strat)
    (R : RevealerLevel T (fun t => cfgAt T strat t)) (D : ℕ) (hD : 3 ≤ D)
    (hL : R.L = 1) (hi : R.i = D - 3)
    (t : ℕ) (hgoal : Dispersed (cfgAt T strat t)) :
    (D - 1) * (D - 2) / 2 ≤ t := by
  have h1 := theoremA_dispersion hn hk T strat hlegal R t hgoal
  have h2 := t_total T R
  have h3 : R.L * ((R.i + 1) * (R.i + 2) / 2) = (D - 1) * (D - 2) / 2 := by
    rw [hL, hi]
    simp only [Nat.one_mul]
    rw [show D - 3 + 1 = D - 2 by omega, show D - 3 + 2 = D - 1 by omega, Nat.mul_comm]
  have h4 : R.L * ((R.i + 1) * (R.i + 2) / 2) ≤ t := by
    rw [← h2]
    exact h1
  rw [h3] at h4
  exact h4

/-- **The `Ω(D²)` bound of Theorem A, CONDITIONAL on `RevealerLevel`.**  For every `D ≥ 3`, on
a tree of `n` nodes carrying a level `R : RevealerLevel` with `R.L = 1` and `R.i = D - 3` (a
hypothesis, as in `theoremA`; `D` is tied to the tree only through `hi`), the number of rounds
needed to disperse `n` agents is at least `D²/16`: the report's `T(n,D) ≥ C(D-1,2) ≥ D²/16`
under that hypothesis, not an unconditional bound for every rooted tree of height `D`. -/
theorem theoremA_d2_div_16 {n : ℕ} (hn : Fintype.card V = n) (hk : k = n)
    (T : RootedTree V) (strat : Strategy T k) (hlegal : Legal T strat)
    (R : RevealerLevel T (fun t => cfgAt T strat t)) (D : ℕ) (hD : 3 ≤ D)
    (hL : R.L = 1) (hi : R.i = D - 3)
    (t : ℕ) (hgoal : Dispersed (cfgAt T strat t)) :
    D ^ 2 ≤ 16 * t := by
  have h1 := theoremA hn hk T strat hlegal R D hD hL hi t hgoal
  have h2 : D ^ 2 ≤ 8 * ((D - 1) * (D - 2)) := d2_le_8_mul D hD
  have heven : Even ((D - 1) * (D - 2)) := by
    rw [Nat.mul_comm]
    simpa only [show D - 2 + 1 = D - 1 by omega] using (even_mul_consecutive (D - 2))
  have h4 : (((D - 1) * (D - 2) / 2 : ℕ) : ℚ) = (((D - 1) * (D - 2) : ℕ) : ℚ) / 2 :=
    cast_div_two_of_even heven
  have h5 : ((16 * ((D - 1) * (D - 2) / 2) : ℕ) : ℚ)
      = ((8 * ((D - 1) * (D - 2) : ℕ) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_mul, h4]
    ring
  have h3 : 16 * ((D - 1) * (D - 2) / 2) = 8 * ((D - 1) * (D - 2) : ℕ) := by
    exact_mod_cast h5
  have h6 : 8 * ((D - 1) * (D - 2) : ℕ) ≤ 16 * t := by
    have h7 : 16 * ((D - 1) * (D - 2) / 2) ≤ 16 * t := Nat.mul_le_mul_left _ h1
    omega
  omega

end MobilityMatters.Theorems.TreeDispersionDSquared
