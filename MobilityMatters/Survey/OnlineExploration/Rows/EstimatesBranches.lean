module

public import MobilityMatters.Survey.OnlineExploration.Rows.EstimatesSparse

@[expose] public section

/-!
# Online exploration, variant `estimates`: a rule with ratio below `min(ϑ, 2)` on graphs with side branches

Hub task #7508, on row E2, `obligation_lb_Gehnen2025Graph_estimates_0`: no algorithm has a competitive ratio
below `min(ϑ, 2)` ([Gehnen2025Graph], Theorem 3, p. 7, and Remark 4, p. 9; `ϑ` is the paper's `α`; the problem is
Definition 2, p. 3).

**Row E2 is not proved here, and not refuted.**  It stays open for `5/3 < ϑ < 941/251` (`EstimatesUpper`).  This file gives a robot
strategy that stays below `min(ϑ, 2)` on trees of blocks, not on all instances.

**Result.**  One rule, `branchesRule`, explores every instance with ratio at most `ϑ`.  On every **tree of blocks** (`BranchBlocks`), for
every start `s` and every end `t`, with a factor `Λ ≤ 3`, its ratio is at most

* `(1 + 7Λ)/8` in every case (`branchesRule_blocks`).  This is below `min(ϑ, 2)` if `Λ < 15/7` and `7Λ < 8ϑ - 1`; with one interval for all
  links, for `1 < ϑ < 15/7` (`branchesRule_uniform`), so also for `5/3 < ϑ < 15/7`;
* `(1 + Λ)/2` if in every block entry and exit are equal or linked (`branchesRule_blocks_linked`), for example if all blocks are complete.

A tree of blocks is a graph whose links are divided into blocks, where two blocks share at most one node, a *cut node*.  Every
block is complete or complete bipartite with equal sides, of any size; single links are blocks, so all trees are included.  Any number
of blocks may hang at any node, and `t` may be anywhere.  Inside one block any two announced intervals lie within the factor `Λ`;
different blocks are not compared, and a block that is a single link may have any interval.  `EstimatesSparse` needed blocks
in a row, joined by bridges, with entry and exit on different sides of a bipartite block.

Explicit families (`branchKnown`, `branchesRule_families`): `N` blocks with one common `k` new nodes each, complete and bipartite blocks mixed, block `j`
hung at an arbitrary earlier node `f j`, `t` arbitrary.  Trees mixing block sizes are not covered by `branchesRule_families`; they rest on the `BranchTree`/`BranchBlocks` hypothesis of `branchesRule_blocks`, `branchesRule_blocks_linked` and `branchesRule_lt`.

## The argument

The robot treats a block by the nearest-node rule: go to the cheapest unvisited neighbour in the block other than the exit; if there is
none, go to the exit.  At a cut node it explores the side branches first, then the block it came through, then the block that leads to `t`.

* *Entry and exit.*  The entry of a block is its node nearest to `s`, the exit its node nearest to `t`: the projections of `s` and
  `t` (`BranchLayout.proj`).  For a side branch they are equal, and the walk in the block is closed.
* *The invariant* (`BranchInv`).  For every block `j` there is a walk of the rule inside `j` that ends at the projection of the
  robot, and the walk of the robot is made of these walks.  A move in one block changes no other projection, so it extends one walk.
* *Composition* (`branch_follows_ratio`).  Projection to a block maps an offline walk to a walk in this block (`sparse_project`), and the prices
  add up, since every link lies in one block.  So the ratio on the graph is at most the largest ratio of a block (`BranchLocal`).
  This step holds for all blocks, not only for the two kinds.
* *Closed walk in a block* (`branch_closed`).  Every node pays when the robot leaves it.  Of two linked nodes one pays at most the link.
  An offline walk enters and leaves every node, so the payments are at most `(1 + Λ)/2` times its price.
* *Open walk, entry and exit linked* (`branch_open`): `sparse_block`.
* *Open walk, entry and exit on the same side* (`branch_again`).  The robot reaches the exit when one node is left, goes there and
  returns.  This costs one more link.  An offline walk repeats a node too, since the sides alternate, and uses at least `4` links; this
  gives `(1 + 7Λ)/8`.

## Numerical test (before the proofs, not used in them)

Worst ratio of this rule at `θ = 2`, one interval for all links, weights `1` and `2` only, ties by node number.  Up to 9 links all weights were
tried; above that a local search of 20 CPU-seconds was used, and its values are not upper limits.

| class | worst ratio | bound here |
|---|---|---|
| side branch `K₃`, `K₄`, `K₅` at `s`, then a link to `t` | 1.000; 1.200; 1.333 | 1.5 |
| side branch `K₂,₂`, `K₃,₃` at `s`, then a link to `t` | 1.000; 1.286 | 1.5 |
| `K₂,₂`, `K₃,₃`, `K₄,₄` with `s` and `t` on the same side | 1.500; **1.667**; 1.625 | 1.875 |
| `K₂,₂`, `K₃,₃` with `s` and `t` on different sides | 1.000; 1.400 | 1.5 |
| two `K₃` at `s`, `t` in one of them | 1.000 | 1.5 |
| `K₂,₂` (same side) with a second `K₂,₂` at `t`, or at a middle node | 1.250; 1.250 | 1.875 |
| `K₄` as a side branch at `s`, then `K₂,₂` (same side) | 1.375 | 1.875 |

## Which instances are missing

* Graphs with a block that is neither complete nor complete bipartite with equal sides: cycles with 5 or more nodes, grids, `K_{p,q}` with
  `p ≠ q`.
* Blocks (other than single links) in which two announced intervals differ by more than the factor `Λ`; one interval for all links
  with `ϑ ≥ 15/7`, or with `ϑ ≥ 3` if in every block entry and exit are equal or linked.
* The class is given by a layout (`BranchTree`) seen from `s`.  That every connected graph whose maximal 2-connected parts are of the two
  kinds has such a layout for every `s` is the block tree of graph theory; it is NOT proved here.  The families are proved to have one.

On the missing instances only the ratio `ϑ` is proved for this rule.

## Status

| source | Lean | status |
|---|---|---|
| (none) closed walk of the rule in a block, factor `(1 + Λ)/2` | `branch_closed` | PROVED (hypotheses: payments of the rule, weights in `[m, Λ m]`, `m > 0`, `Λ ≥ 1`) |
| (none) open walk, entry and exit linked, factor `(1 + Λ)/2` | `branch_open` | PROVED (hypotheses: `0 < m`, `1 ≤ Λ ≤ 3`, weights in `[m, Λ m]`, `g ≠ e`, `BranchPaid`, `g ∈ B`, `e ∈ B`, a walk `g :: P` ending at `e`, chained and through all of `B`) |
| (none) open walk with a round trip, factor `(1 + 7Λ)/8` | `branch_again` | PROVED (hypotheses: as above, two colours, at least 4 nodes, an even number) |
| (none) one block of the two kinds | `branch_local` | PROVED (hypotheses: `BranchKind`, weights in `[m, Λ m]`, `1 ≤ Λ ≤ 3`) |
| (none) composition: the block rule explores, with the largest ratio of a block | `branch_follows_solves`, `branch_follows_ratio` | PROVED (hypothesis: `BranchGood`, that is `BranchTree` and `BranchLocal` for every block) |
| [Gehnen2025Graph] Thm 5 p. 9 (ratio `ϑ`), for the rule `branchesRule` | `branchesRule_solves`, `branchesRule_ratio_le_vartheta` | PROVED (no hypothesis: every instance) |
| (none) ratio at most `(1 + 7Λ)/8` on trees of blocks | `branchesRule_blocks` | PROVED (hypotheses: `BranchBlocks`, `Λ ≤ 3`) |
| (none) ratio at most `(1 + Λ)/2` on trees of blocks | `branchesRule_blocks_linked` | PROVED (hypotheses: `BranchBlocks`, `Λ ≤ 3`, entry and exit of every block equal or linked) |
| (none) ratio below `min(ϑ, 2)` on trees of blocks | `branchesRule_lt` | PROVED (hypotheses: `BranchBlocks`, `Λ < 15/7`, `7Λ < 8ϑ - 1`) |
| (none) the same with one interval for all links | `branchesRule_uniform` | PROVED (hypotheses: `BranchTree`, `BranchKind` for every block, `1 < ϑ < 15/7`) |
| (none) the two families, mixed | `branchFamily_tree`, `branchFamily_kind`, `branchesRule_families` | PROVED (hypotheses: `k ≥ 1`, `f j ≤ k * j`, `k` odd if a block is bipartite, `t ≠ 0`; for the ratio `1 < θ < 15/7`) |
| [Gehnen2025Graph] Thm 3 p. 7, Remark 4 p. 9 for all `ϑ ≥ 1` (row E2) | none | STATED ONLY: open for `5/3 < ϑ < 941/251` |

## What is not covered

* Item (1) of the brief, a lower bound above the known ones: not attempted.
* Item (3) of the brief, a strategy below `min(ϑ, 2)` on ALL instances for some `ϑ`: not reached.
* Whether `(1 + 7Λ)/8` and `(1 + Λ)/2` are best possible on trees of blocks.
* `branchesRule` may differ from `sparseRule` on complete graphs and on chains of blocks; no comparison of the two ratios is proved.
* Randomised algorithms.
-/

namespace MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches

open MobilityMatters.Assemble.WeightEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimates
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesComplete
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesLowTheta
open MobilityMatters.Survey.OnlineExploration.RowsEstimatesSparse

/-! ## The rule inside one block -/

section Local

variable {V : Type} [DecidableEq V]

/-- A link of the block `B`. -/
def BranchLink (G : SimpleGraph V) (B : Finset V) (a b : V) : Prop := G.Adj a b ∧ a ∈ B ∧ b ∈ B

omit [DecidableEq V] in
/-- Links have no direction. -/
theorem BranchLink.symm {G : SimpleGraph V} {B : Finset V} {a b : V} (h : BranchLink G B a b) : BranchLink G B b a :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

/-- **A move of the rule inside the block `B` with exit `e`**, from `x` to `y` after the walk `l`: to the cheapest unvisited neighbour
other than the exit; if there is none and the robot is not at the exit, to the exit. -/
def BranchStep (G : SimpleGraph V) (w : Sym2 V → ℝ) (B : Finset V) (e : V) (l : List V) (x y : V) : Prop :=
  (y ∈ B ∧ y ∉ l ∧ y ≠ e ∧ G.Adj x y ∧ ∀ z ∈ B, z ∉ l → z ≠ e → G.Adj x z → w s(x, y) ≤ w s(x, z)) ∨
    (y = e ∧ x ≠ e ∧ ∀ z ∈ B, z ∉ l → G.Adj x z → z = e)

/-- **The walks of the rule inside one block** with entry `g` and exit `e`: the walk and its last node.  `g = e` is allowed: then the
walk is closed. -/
inductive BranchWalk (G : SimpleGraph V) (w : Sym2 V → ℝ) (B : Finset V) (g e : V) : List V → V → Prop
  | start : BranchWalk G w B g e [g] g
  | step {l : List V} {x y : V} : BranchWalk G w B g e l x → BranchStep G w B e l x y → BranchWalk G w B g e (l ++ [y]) y

omit [DecidableEq V] in
/-- One more step costs the weight of the link used. -/
theorem branch_walkWeight_concat (w : Sym2 V → ℝ) (y : V) (l : List V) (x : V) (h : l.getLast? = some x) :
    walkWeight w (l ++ [y]) = walkWeight w l + w s(x, y) := by
  obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.1 h
  exact walkWeight_snoc w p x y

section Basic

variable {G : SimpleGraph V} {w : Sym2 V → ℝ} {B : Finset V} {g e : V}

omit [DecidableEq V] in
/-- The recorded node is the last one. -/
theorem BranchWalk.last {l : List V} {x : V} (h : BranchWalk G w B g e l x) : l.getLast? = some x := by
  cases h <;> simp

omit [DecidableEq V] in
/-- The entry has been visited. -/
theorem BranchWalk.entry {l : List V} {x : V} (h : BranchWalk G w B g e l x) : g ∈ l := by
  induction h with
  | start => simp
  | step _ _ ih => simp [ih]

omit [DecidableEq V] in
/-- The walk stays in the block. -/
theorem BranchWalk.inside (hg : g ∈ B) (he : e ∈ B) {l : List V} {x : V} (h : BranchWalk G w B g e l x) :
    ∀ z ∈ l, z ∈ B := by
  induction h with
  | start => simpa using hg
  | step _ hs ih =>
    intro z hz
    rcases List.mem_append.1 hz with hz | hz
    · exact ih z hz
    · rw [List.mem_singleton.1 hz]
      rcases hs with hs | hs
      · exact hs.1
      · exact hs.1 ▸ he

/-- Every step visits a new node or ends at the exit, so the walk is short. -/
theorem BranchWalk.short {l : List V} {x : V} (h : BranchWalk G w B g e l x) :
    l.length + (if x = e then 0 else 1) ≤ 2 * l.toFinset.card := by
  induction h with
  | start => simp only [List.length_singleton, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.card_singleton]; split_ifs <;> omega
  | @step l x y _ hs ih =>
    have h1 : (l ++ [y]).toFinset = insert y l.toFinset := by ext; simp
    rw [h1, List.length_append, List.length_singleton]
    rcases hs with hs | hs
    · rw [Finset.card_insert_of_notMem (by simpa using hs.2.1), ite_eq_right hs.2.2.1]
      omega
    · have := Finset.card_le_card (Finset.subset_insert y l.toFinset)
      rw [ite_eq_right hs.2.1] at ih
      rw [ite_eq_left hs.1]
      omega

/-- **What the block has to guarantee** for the ratio `β`: the rule is never stuck before the exit; at the exit it stops only when the
block is explored; then its walk costs at most `β` times any walk in the block from `g` to `e` through all nodes. -/
def BranchLocal (G : SimpleGraph V) (w : Sym2 V → ℝ) (B : Finset V) (g e : V) (β : ℝ) : Prop :=
  ∀ l x, BranchWalk G w B g e l x →
    (x ≠ e → (∀ z ∈ B, z ∉ l → G.Adj x z → z = e) → G.Adj x e) ∧
    (x = e → (∀ z ∈ B, z ∉ l → G.Adj x z → z = e) → ∀ z ∈ B, z ∈ l) ∧
    (x = e → (∀ z ∈ B, z ∈ l) → ∀ P, (g :: P).getLast? = some e → (g :: P).IsChain (BranchLink G B) →
      (∀ v, v ∈ g :: P ↔ v ∈ B) → walkWeight w l ≤ β * walkWeight w (g :: P))

/-- **Payments**: the nodes of `S` have paid, `c v` is the price of the link by which the robot left `v`. -/
structure BranchPaid (G : SimpleGraph V) (w : Sym2 V → ℝ) (B : Finset V) (g e : V) (S : Finset V) (c : V → ℝ) : Prop where
  pay : ∀ v ∈ S, ∃ y, BranchLink G B v y ∧ c v = w s(v, y)
  pair : ∀ a ∈ S, ∀ b ∈ S, BranchLink G B a b → c a ≤ w s(a, b) ∨ c b ≤ w s(a, b)
  later : ∀ a ∈ S, ∀ b, BranchLink G B a b → b ∉ S → b ≠ e → c a ≤ w s(a, b)
  first : g ∈ S → ∀ b, BranchLink G B g b → b ≠ e → c g ≤ w s(g, b)

/-- The robot leaves `x` and pays. -/
theorem BranchPaid.insert {S : Finset V} {c : V → ℝ} (H : BranchPaid G w B g e S c) {x y : V} (hx : x ∉ S)
    (hxy : BranchLink G B x y) (hxe : x ≠ e ∨ S = ∅) (hg : x = g → S = ∅)
    (hn : ∀ b, BranchLink G B x b → b ∉ insert x S → b ≠ e → w s(x, y) ≤ w s(x, b)) :
    BranchPaid G w B g e (insert x S) (Function.update c x (w s(x, y))) := by
  have hne : ∀ v ∈ S, v ≠ x := fun v hv h => hx (h ▸ hv)
  have key : ∀ b ∈ S, BranchLink G B x b → c b ≤ w s(x, b) := by
    intro b hb hl
    rcases hxe with h | h
    · rw [Sym2.eq_swap]; exact H.later b hb x hl.symm hx h
    · rw [h] at hb; simp at hb
  refine ⟨fun v hv => ?_, fun a ha b hb hab => ?_, fun a ha b hab hb hbe => ?_, fun hgS b hb hbe => ?_⟩
  · rcases Finset.mem_insert.1 hv with rfl | hv
    · exact ⟨y, hxy, by simp⟩
    · rw [Function.update_of_ne (hne v hv)]; exact H.pay v hv
  · rcases Finset.mem_insert.1 ha with ha' | ha'
    · rcases Finset.mem_insert.1 hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab.1.ne
      · right; rw [Function.update_of_ne (hne b hb'), ha']; exact key b hb' (ha' ▸ hab)
    · rcases Finset.mem_insert.1 hb with hb' | hb'
      · left; rw [Function.update_of_ne (hne a ha'), hb', Sym2.eq_swap]; exact key a ha' (hb' ▸ hab.symm)
      · rw [Function.update_of_ne (hne a ha'), Function.update_of_ne (hne b hb')]; exact H.pair a ha' b hb' hab
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · rw [Function.update_self]; exact hn b hab hb hbe
    · rw [Function.update_of_ne (hne a ha)]
      exact H.later a ha b hab (fun h => hb (Finset.mem_insert_of_mem h)) hbe
  · by_cases h : g = x
    · subst h
      rw [Function.update_self]
      refine hn b hb ?_ hbe
      rw [hg rfl]
      simpa using hb.1.ne.symm
    · rw [Function.update_of_ne h]
      exact H.first ((Finset.mem_insert.1 hgS).resolve_left h) b hb hbe

/-- The sum of the payments after one more payment. -/
theorem branch_sum_insert {S : Finset V} (c : V → ℝ) {x : V} (hx : x ∉ S) (q : ℝ) :
    ∑ v ∈ insert x S, Function.update c x q v = ∑ v ∈ S, c v + q := by
  rw [Finset.sum_insert hx, Function.update_self, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun v hv => Function.update_of_ne (by rintro rfl; exact hx hv) _ _

/-- **The first part of the walk**: no node is repeated, all visited nodes except the current one have paid. -/
structure BranchRun (G : SimpleGraph V) (w : Sym2 V → ℝ) (B : Finset V) (g e : V) (l : List V) (x : V) (S : Finset V)
    (c : V → ℝ) : Prop where
  paid : BranchPaid G w B g e S c
  notin : x ∉ S
  nodes : l.toFinset = insert x S
  cost : walkWeight w l = ∑ v ∈ S, c v
  beg : (S = ∅ ∧ x = g) ∨ g ∈ S
  ex : e ∈ insert x S → e = g
  sub : insert x S ⊆ B
  cnt : ∀ col : V → Bool, (∀ a b, BranchLink G B a b → col a ≠ col b) →
    ((insert x S).filter (fun v => col v = col g)).card =
      ((insert x S).filter (fun v => ¬ col v = col g)).card + if col x = col g then 1 else 0

/-- **The two kinds of blocks**: complete, or complete bipartite with equal sides. -/
def BranchKind (G : SimpleGraph V) (B : Finset V) : Prop :=
  (∀ a ∈ B, ∀ b ∈ B, a ≠ b → G.Adj a b) ∨
    ∃ col : V → Bool, (∀ a ∈ B, ∀ b ∈ B, G.Adj a b ↔ col a ≠ col b) ∧
      (B.filter (fun v => col v = true)).card = (B.filter (fun v => col v = false)).card

omit [DecidableEq V] in
/-- The two sides are equal, named after the side of `g`. -/
theorem branch_sides {col : V → Bool} (h : (B.filter (fun v => col v = true)).card = (B.filter (fun v => col v = false)).card)
    (g : V) : (B.filter (fun v => col v = col g)).card = (B.filter (fun v => ¬ col v = col g)).card := by
  cases hg : col g
  · simpa using h.symm
  · simpa using h

variable {l : List V} {x : V} {S : Finset V} {c : V → ℝ}

/-- The visited nodes. -/
theorem BranchRun.mem (H : BranchRun G w B g e l x S c) (z : V) : z ∈ l ↔ z ∈ insert x S := by
  rw [← H.nodes, List.mem_toFinset]

/-- In the first part of the walk the robot is at the exit only at the start of a closed walk. -/
theorem BranchRun.at_exit (H : BranchRun G w B g e l x S c) (hx : x = e) : S = ∅ ∧ e = g := by
  have h1 := H.ex (by rw [hx]; exact Finset.mem_insert_self _ _)
  rcases H.beg with h | h
  · exact ⟨h.1, h1⟩
  · exact absurd (hx.trans h1 ▸ h) H.notin

/-- In the first part of the walk the robot is at the entry only at the start. -/
theorem BranchRun.at_entry (H : BranchRun G w B g e l x S c) (hx : x = g) : S = ∅ := by
  rcases H.beg with h | h
  · exact h.1
  · exact absurd (hx ▸ h) H.notin

/-- The entry has been visited. -/
theorem BranchRun.entry_mem (H : BranchRun G w B g e l x S c) : g ∈ insert x S := by
  rcases H.beg with h | h
  · rw [h.2]; exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem h

/-- The start of the walk. -/
theorem branchRun_start (hg : g ∈ B) : BranchRun G w B g e [g] g ∅ (fun _ => 0) where
  paid := ⟨by simp, by simp, by simp, by simp⟩
  notin := by simp
  nodes := by simp
  cost := by simp [walkWeight]
  beg := Or.inl ⟨rfl, rfl⟩
  ex := by simp
  sub := by simpa using hg
  cnt := by
    intro col _
    simp [Finset.filter_singleton]

/-- A step to a new node. -/
theorem BranchRun.next (H : BranchRun G w B g e l x S c) (hl : l.getLast? = some x) {y : V} (hy : y ∈ B) (hyl : y ∉ l) (hye : y ≠ e)
    (hxy : G.Adj x y) (hn : ∀ z ∈ B, z ∉ l → z ≠ e → G.Adj x z → w s(x, y) ≤ w s(x, z)) :
    BranchRun G w B g e (l ++ [y]) y (insert x S) (Function.update c x (w s(x, y))) := by
  have hxB : x ∈ B := H.sub (Finset.mem_insert_self _ _)
  have hyS : y ∉ insert x S := by rwa [← H.mem]
  refine ⟨H.paid.insert H.notin ⟨hxy, hxB, hy⟩ ?_ H.at_entry (fun b hb hbS hbe => hn b hb.2.2 (by rwa [H.mem]) hbe hb.1), hyS, ?_, ?_,
    Or.inr H.entry_mem, ?_, ?_, ?_⟩
  · by_cases h : x = e
    · exact Or.inr (H.at_exit h).1
    · exact Or.inl h
  · rw [List.toFinset_append, H.nodes]; ext; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_singleton]; tauto
  · rw [branch_walkWeight_concat w y l x hl, H.cost, branch_sum_insert c H.notin]
  · intro h
    exact H.ex ((Finset.mem_insert.1 h).resolve_left (Ne.symm hye))
  · exact Finset.insert_subset hy H.sub
  · intro col hcol
    have h1 := H.cnt col hcol
    have h2 := hcol x y ⟨hxy, hxB, hy⟩
    rw [Finset.filter_insert (p := fun v => col v = col g), Finset.filter_insert (p := fun v => ¬ col v = col g)]
    by_cases hc : col y = col g
    · have hx : ¬ col x = col g := fun h => h2 (h.trans hc.symm)
      rw [ite_eq_right hx] at h1
      rw [ite_eq_left hc, ite_eq_right (not_not.2 hc), ite_eq_left hc,
        Finset.card_insert_of_notMem (fun h => hyS (Finset.mem_filter.1 h).1), h1]
    · have hx : col x = col g := by
        revert h2 hc
        cases col x <;> cases col y <;> cases col g <;> simp
      rw [ite_eq_left hx] at h1
      rw [ite_eq_right hc, ite_eq_left hc, ite_eq_right hc,
        Finset.card_insert_of_notMem (fun h => hyS (Finset.mem_filter.1 h).1), h1]

/-- **When no new neighbour is left** except the exit, the robot is next to the exit, and either everything else is visited, or the block
is bipartite with entry and exit on the same side, and one node is left. -/
theorem BranchRun.stuck (H : BranchRun G w B g e l x S c) (hk : BranchKind G B) (he : e ∈ B) (hxe : x ≠ e)
    (hno : ∀ z ∈ B, z ∉ l → G.Adj x z → z = e) :
    G.Adj x e ∧ ((∀ z ∈ B, z ≠ e → z ∈ insert x S) ∨
      (g ≠ e ∧ ¬ G.Adj g e ∧ ∃ b ∈ B, b ≠ e ∧ b ∉ insert x S ∧ G.Adj e b ∧ ∀ z ∈ B, z ≠ e → z ≠ b → z ∈ insert x S)) := by
  have hxT := Finset.mem_insert_self x S
  have hxB : x ∈ B := H.sub hxT
  have hno' : ∀ z ∈ B, G.Adj x z → z ≠ e → z ∈ insert x S := by
    intro z hz ha hze
    by_contra h
    exact hze (hno z hz (by rwa [H.mem]) ha)
  have hgT := H.entry_mem
  have hgB := H.sub hgT
  rcases hk with hk | ⟨col, hcol, hcard⟩
  · refine ⟨hk x hxB e he hxe, Or.inl fun z hz hze => ?_⟩
    by_cases h : z = x
    · rw [h]; exact hxT
    · exact hno' z hz (hk x hxB z hz (Ne.symm h)) hze
  have hs := branch_sides hcard g
  have hcnt := H.cnt col (fun a b h => (hcol a h.2.1 b h.2.2).1 h.1)
  have hsub := H.sub
  have hexg := H.ex
  generalize insert x S = T at *
  have hTA : T.filter (fun v => col v = col g) ⊆ B.filter (fun v => col v = col g) := Finset.filter_subset_filter _ hsub
  have hTB : T.filter (fun v => ¬ col v = col g) ⊆ B.filter (fun v => ¬ col v = col g) := Finset.filter_subset_filter _ hsub
  have cA := Finset.card_le_card hTA
  have cB := Finset.card_le_card hTB
  have full : ∀ {p : V → Prop} [DecidablePred p], T.filter p ⊆ B.filter p → (B.filter p).card ≤ (T.filter p).card →
      ∀ z ∈ B, p z → z ∈ T := by
    intro p _ h1 h2 z hz hp
    have := Finset.eq_of_subset_of_card_le h1 h2
    exact (Finset.mem_filter.1 (this ▸ Finset.mem_filter.2 ⟨hz, hp⟩ : z ∈ T.filter p)).1
  have two : ∀ {a b : V}, ¬ col a = col g → ¬ col b = col g → col a = col b := by
    intro a b
    cases col a <;> cases col b <;> cases col g <;> simp
  by_cases hx : col x = col g
  · rw [ite_eq_left hx] at hcnt
    have h1 : ∀ z ∈ B, ¬ col z = col g → z ≠ e → z ∈ T := fun z hz h hze =>
      hno' z hz ((hcol x hxB z hz).2 (fun h' => h (h'.symm.trans hx))) hze
    by_cases h2 : ¬ col e = col g ∧ e ∉ T
    · have h3 : B.filter (fun v => ¬ col v = col g) ⊆ insert e (T.filter (fun v => ¬ col v = col g)) := by
        intro z hz
        obtain ⟨hz, hzc⟩ := Finset.mem_filter.1 hz
        by_cases hze : z = e
        · rw [hze]; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h1 z hz hzc hze, hzc⟩)
      have h4 := (Finset.card_le_card h3).trans (Finset.card_insert_le _ _)
      refine ⟨(hcol x hxB e he).2 (fun h => h2.1 (h.symm.trans hx)), Or.inl fun z hz hze => ?_⟩
      by_cases hzc : col z = col g
      · exact full hTA (by omega) z hz hzc
      · exact h1 z hz hzc hze
    · exfalso
      have h3 : B.filter (fun v => ¬ col v = col g) ⊆ T.filter (fun v => ¬ col v = col g) := by
        intro z hz
        obtain ⟨hz, hzc⟩ := Finset.mem_filter.1 hz
        refine Finset.mem_filter.2 ⟨?_, hzc⟩
        by_cases hze : z = e
        · by_contra h
          exact h2 ⟨hze ▸ hzc, hze ▸ h⟩
        · exact h1 z hz hzc hze
      have h4 := Finset.card_le_card h3
      omega
  · rw [ite_eq_right hx] at hcnt
    have h1 : ∀ z ∈ B, col z = col g → z ≠ e → z ∈ T := fun z hz h hze =>
      hno' z hz ((hcol x hxB z hz).2 (fun h' => hx (h'.trans h))) hze
    by_cases heT : e ∈ T
    · have hg := hexg heT
      have h3 : B.filter (fun v => col v = col g) ⊆ T.filter (fun v => col v = col g) := by
        intro z hz
        obtain ⟨hz, hzc⟩ := Finset.mem_filter.1 hz
        refine Finset.mem_filter.2 ⟨?_, hzc⟩
        by_cases hze : z = e
        · rw [hze]; exact heT
        · exact h1 z hz hzc hze
      have h4 := Finset.card_le_card h3
      refine ⟨(hcol x hxB e he).2 (by rwa [hg]), Or.inl fun z hz hze => ?_⟩
      by_cases hzc : col z = col g
      · exact h1 z hz hzc hze
      · exact full hTB (by omega) z hz hzc
    · by_cases hec : col e = col g
      · have hge : g ≠ e := fun h => heT (h ▸ hgT)
        have h3 : B.filter (fun v => col v = col g) ⊆ insert e (T.filter (fun v => col v = col g)) := by
          intro z hz
          obtain ⟨hz, hzc⟩ := Finset.mem_filter.1 hz
          by_cases hze : z = e
          · rw [hze]; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨h1 z hz hzc hze, hzc⟩)
        have h4 := (Finset.card_le_card h3).trans (Finset.card_insert_le _ _)
        have h5 : (T.filter (fun v => col v = col g)).card < (B.filter (fun v => col v = col g)).card :=
          Finset.card_lt_card ⟨hTA, fun h => heT (Finset.mem_filter.1 (h (Finset.mem_filter.2 ⟨he, hec⟩))).1⟩
        have h6 : (B.filter (fun v => ¬ col v = col g) \ T.filter (fun v => ¬ col v = col g)).card = 1 := by
          rw [Finset.card_sdiff_of_subset hTB]; omega
        obtain ⟨b, hb⟩ := Finset.card_eq_one.1 h6
        have hb' : b ∈ B.filter (fun v => ¬ col v = col g) \ T.filter (fun v => ¬ col v = col g) := by rw [hb]; simp
        obtain ⟨b1, b2⟩ := Finset.mem_sdiff.1 hb'
        obtain ⟨b1, b3⟩ := Finset.mem_filter.1 b1
        refine ⟨(hcol x hxB e he).2 (by rwa [hec]), Or.inr ⟨hge, fun h => (hcol g hgB e he).1 h hec.symm, b, b1, ?_, ?_, ?_, ?_⟩⟩
        · rintro rfl; exact b3 hec
        · exact fun h => b2 (Finset.mem_filter.2 ⟨h, b3⟩)
        · exact (hcol e he b b1).2 (fun h => b3 (h.symm.trans hec))
        · intro z hz hze hzb
          by_cases hzc : col z = col g
          · exact h1 z hz hzc hze
          · by_contra h
            have : z ∈ B.filter (fun v => ¬ col v = col g) \ T.filter (fun v => ¬ col v = col g) :=
              Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨hz, hzc⟩, fun h' => h (Finset.mem_filter.1 h').1⟩
            rw [hb] at this
            exact hzb (Finset.mem_singleton.1 this)
      · exfalso
        have h3 : B.filter (fun v => col v = col g) ⊆ T.filter (fun v => col v = col g) := by
          intro z hz
          obtain ⟨hz, hzc⟩ := Finset.mem_filter.1 hz
          exact Finset.mem_filter.2 ⟨h1 z hz hzc (fun h => hec (h ▸ hzc)), hzc⟩
        have h4 := Finset.card_le_card h3
        exact heT (full hTB (by omega) e he hec)

/-- At the exit in the first part of the walk, a block without new neighbours has no other node. -/
theorem BranchRun.alone (H : BranchRun G w B g e l x S c) (hk : BranchKind G B) (hx : x = e)
    (hno : ∀ z ∈ B, z ∉ l → G.Adj x z → z = e) : ∀ z ∈ B, z ∈ l := by
  obtain ⟨hS, hg⟩ := H.at_exit hx
  have hxl : x ∈ l := (H.mem x).2 (Finset.mem_insert_self _ _)
  have hxB : x ∈ B := H.sub (Finset.mem_insert_self _ _)
  have hadj : ∀ z ∈ B, G.Adj x z → False := by
    intro z hz ha
    by_cases hzl : z ∈ l
    · have := (H.mem z).1 hzl
      rw [hS] at this
      have h2 : z = x := by simpa using this
      exact ha.ne h2.symm
    · exact ha.ne (hx.trans (hno z hz hzl ha).symm)
  rcases hk with hk | ⟨col, hcol, hcard⟩
  · intro z hz
    by_cases h : z = x
    · rwa [h]
    · exact absurd (hk x hxB z hz (Ne.symm h)) (hadj z hz)
  · exfalso
    have hs := branch_sides hcard g
    have hxg : x = g := hx.trans hg
    have h1 : (B.filter (fun v => ¬ col v = col g)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro z hz h
      exact hadj z hz ((hcol x hxB z hz).2 (by rw [hxg]; exact fun h' => h h'.symm))
    rw [h1, Finset.card_empty, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hs
    exact hs hxB (by rw [hxg])

/-- **The states of the walk in a block.**  `run`: the first part.  `done`: back at the exit, everything visited (`S` is the whole block
if the walk is closed, and the block without the exit otherwise).  `back`, `last`, `again`: entry and exit on the same side of a
bipartite block; the robot reaches the exit when one node `b` is left, goes to `b`, and returns. -/
inductive BranchState (G : SimpleGraph V) (w : Sym2 V → ℝ) (B : Finset V) (g e : V) (l : List V) (x : V) : Prop
  | run (S : Finset V) (c : V → ℝ) (H : BranchRun G w B g e l x S c)
  | done (c : V → ℝ) (hx : x = e) (hc : BranchPaid G w B g e (if g = e then B else B.erase e) c)
      (cost : walkWeight w l = ∑ v ∈ (if g = e then B else B.erase e), c v) (cov : ∀ z ∈ B, z ∈ l)
  | back (c : V → ℝ) (b : V) (hx : x = e) (hge : g ≠ e) (hna : ¬ G.Adj g e) (hb : BranchLink G B e b) (hbg : b ≠ g) (hbl : b ∉ l)
      (hc : BranchPaid G w B g e ((B.erase e).erase b) c) (cost : walkWeight w l = ∑ v ∈ (B.erase e).erase b, c v)
      (cov : ∀ z ∈ B, z ≠ b → z ∈ l)
  | last (c : V → ℝ) (hge : g ≠ e) (hna : ¬ G.Adj g e) (hb : BranchLink G B e x) (hbg : x ≠ g)
      (hc : BranchPaid G w B g e ((B.erase e).erase x) c)
      (cost : walkWeight w l = ∑ v ∈ (B.erase e).erase x, c v + w s(e, x)) (cov : ∀ z ∈ B, z ∈ l)
  | again (c : V → ℝ) (b : V) (hx : x = e) (hge : g ≠ e) (hna : ¬ G.Adj g e) (hb : BranchLink G B e b)
      (hc : BranchPaid G w B g e (B.erase e) c)
      (cost : walkWeight w l = ∑ v ∈ B.erase e, c v + w s(e, b)) (cov : ∀ z ∈ B, z ∈ l)

/-- Every walk of the rule is in one of the states. -/
theorem BranchWalk.state (hk : BranchKind G B) (hg : g ∈ B) (he : e ∈ B) {l : List V} {x : V}
    (h : BranchWalk G w B g e l x) : BranchState G w B g e l x := by
  induction h with
  | start => exact .run _ _ (branchRun_start hg)
  | @step l x y hw hs ih =>
    have hl := hw.last
    cases ih with
    | run S c H =>
      rcases hs with ⟨h1, h2, h3, h4, h5⟩ | ⟨rfl, hxe, hno⟩
      · exact .run _ _ (H.next hl h1 h2 h3 h4 h5)
      obtain ⟨hadj, hcase⟩ := H.stuck hk he hxe hno
      have hxB : x ∈ B := H.sub (Finset.mem_insert_self _ _)
      have hpay := H.paid.insert (y := y) H.notin ⟨hadj, hxB, he⟩ (Or.inl hxe) H.at_entry
        (fun b hb hbS hbe => absurd (hno b hb.2.2 (by rwa [H.mem]) hb.1) hbe)
      have hcost : walkWeight w (l ++ [y]) = ∑ v ∈ insert x S, Function.update c x (w s(x, y)) v := by
        rw [branch_walkWeight_concat w y l x hl, H.cost, branch_sum_insert c H.notin]
      have hmem := H.mem
      have hsub := H.sub
      have hex := H.ex
      have hgT := H.entry_mem
      generalize insert x S = T at *
      rcases hcase with hall | ⟨hge, hna, b, b1, b2, b3, b4, b5⟩
      · have hT : T = if g = y then B else B.erase y := by
          split_ifs with hge
          · refine Finset.Subset.antisymm hsub fun z hz => ?_
            by_cases hze : z = y
            · rw [hze, ← hge]; exact hgT
            · exact hall z hz hze
          · ext z
            rw [Finset.mem_erase]
            exact ⟨fun hz => ⟨fun h => hge (hex (h ▸ hz)).symm, hsub hz⟩, fun hz => hall z hz.2 hz.1⟩
        rw [hT] at hpay hcost
        refine .done _ rfl hpay hcost fun z hz => ?_
        by_cases hze : z = y
        · simp [hze]
        · exact List.mem_append_left _ ((hmem z).2 (hall z hz hze))
      · have hT : T = (B.erase y).erase b := by
          ext z
          rw [Finset.mem_erase, Finset.mem_erase]
          exact ⟨fun hz => ⟨fun h => b3 (h ▸ hz), fun h => hge (hex (h ▸ hz)).symm, hsub hz⟩, fun hz => b5 z hz.2.2 hz.2.1 hz.1⟩
        have hbl : b ∉ l ++ [y] := by
          rw [List.mem_append, List.mem_singleton, hmem]
          exact fun h => h.elim b3 b2
        rw [hT] at hpay hcost
        refine .back _ b rfl hge hna ⟨b4, he, b1⟩ (fun h => b3 (h ▸ hgT)) hbl hpay hcost fun z hz hzb => ?_
        by_cases hze : z = y
        · simp [hze]
        · exact List.mem_append_left _ ((hmem z).2 (b5 z hz hze hzb))
    | done c hx hc cost cov =>
      rcases hs with hs | hs
      · exact absurd (cov y hs.1) hs.2.1
      · exact absurd hx hs.2.1
    | back c b hx hge hna hb hbg hbl hc cost cov =>
      rcases hs with hs | hs
      · obtain rfl : y = b := by
          by_contra h
          exact hs.2.1 (cov y hs.1 h)
        refine .last c hge hna hb hbg hc ?_ fun z hz => ?_
        · rw [branch_walkWeight_concat w y l x hl, cost, hx]
        · by_cases hzy : z = y
          · simp [hzy]
          · exact List.mem_append_left _ (cov z hz hzy)
      · exact absurd hx hs.2.1
    | last c hge hna hb hbg hc cost cov =>
      rcases hs with hs | ⟨rfl, hxe, -⟩
      · exact absurd (cov y hs.1) hs.2.1
      have hT : insert x ((B.erase y).erase x) = B.erase y := Finset.insert_erase (Finset.mem_erase.2 ⟨hxe, hb.2.2⟩)
      have hpay := hc.insert (x := x) (y := y) (by simp) hb.symm (Or.inl hxe) (fun h => absurd h hbg)
        (fun b hb' hbS hbe => absurd (Finset.mem_erase.2 ⟨hbe, hb'.2.2⟩) (hT ▸ hbS))
      have hsum := branch_sum_insert (S := (B.erase y).erase x) c (x := x) (by simp) (w s(x, y))
      rw [hT] at hpay hsum
      refine .again _ x rfl hge hna hb hpay ?_ fun z hz => List.mem_append_left _ (cov z hz)
      rw [branch_walkWeight_concat w y l x hl, cost, hsum]; ring
    | again c b hx hge hna hb hc cost cov =>
      rcases hs with hs | hs
      · exact absurd (cov y hs.1) hs.2.1
      · exact absurd hx hs.2.1

/-! ### The price of a block -/

variable {m Λ : ℝ}

/-- **A closed walk in a block**: factor `(1 + Λ)/2`, since an offline walk leaves and enters every node, `g` included. -/
theorem branch_closed (hm : 0 < m) (hΛ : 1 ≤ Λ) (hw : ∀ a b, BranchLink G B a b → m ≤ w s(a, b) ∧ w s(a, b) ≤ Λ * m)
    {c : V → ℝ} (hc : BranchPaid G w B g e B c) (hg : g ∈ B) {P : List V} (hl : (g :: P).getLast? = some g)
    (hch : (g :: P).IsChain (BranchLink G B)) (hall : ∀ v, v ∈ g :: P ↔ v ∈ B) :
    ∑ v ∈ B, c v ≤ (1 + Λ) / 2 * walkWeight w (g :: P) := by
  have hcb : ∀ v ∈ B, m ≤ c v ∧ c v ≤ Λ * m := by
    intro v hv
    obtain ⟨y, h1, h2⟩ := hc.pay v hv
    rw [h2]; exact hw v y h1
  let c' : V → ℝ := fun v => if v ∈ B then c v else 0
  have hc' : ∀ v ∈ B, c' v = c v := fun v hv => ite_eq_left hv
  have h0 : ∀ v, 0 ≤ c' v := by
    intro v
    by_cases hv : v ∈ B
    · rw [hc' v hv]; linarith [(hcb v hv).1]
    · exact (ite_eq_right hv).ge
  have hp : ∀ a b, BranchLink G B a b → c' a + c' b ≤ 0 + (1 + Λ) * w s(a, b) := by
    intro a b hab
    rw [hc' a hab.2.1, hc' b hab.2.2]
    have h1 := (hw a b hab).1
    have h2 : Λ * m ≤ Λ * w s(a, b) := mul_le_mul_of_nonneg_left h1 (by linarith)
    rcases hc.pair a hab.2.1 b hab.2.2 hab with h | h <;> linarith [(hcb a hab.2.1).2, (hcb b hab.2.2).2]
  have k0 := lowTheta_charge (f := fun e => 0 + (1 + Λ) * w e) hp g P g hl hch
  rw [lowTheta_walkWeight_affine, List.map_cons, List.sum_cons] at k0
  have k1 := lowTheta_sum_le h0 P
  have hP : P.toFinset = B := by
    ext v
    rw [List.mem_toFinset, ← hall]
    refine ⟨List.mem_cons_of_mem _, fun hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · cases P with
      | nil =>
        obtain ⟨y, h1, -⟩ := hc.pay v hg
        have := (hall y).2 h1.2.2
        exact absurd (List.mem_singleton.1 this).symm h1.1.ne
      | cons p P =>
        rw [List.getLast?_cons_cons] at hl
        exact List.mem_of_getLast? hl
    · exact hv
  rw [hP, Finset.sum_congr rfl hc'] at k1
  linarith

/-- **An open walk in a block** without an extra round trip: `sparse_block`. -/
theorem branch_open (hm : 0 < m) (hΛ : 1 ≤ Λ) (hΛ3 : Λ ≤ 3)
    (hw : ∀ a b, BranchLink G B a b → m ≤ w s(a, b) ∧ w s(a, b) ≤ Λ * m) (hge : g ≠ e)
    {c : V → ℝ} (hc : BranchPaid G w B g e (B.erase e) c) (hg : g ∈ B) (he : e ∈ B) {P : List V}
    (hl : (g :: P).getLast? = some e)
    (hch : (g :: P).IsChain (BranchLink G B)) (hall : ∀ v, v ∈ g :: P ↔ v ∈ B) :
    ∑ v ∈ B.erase e, c v ≤ (1 + Λ) / 2 * walkWeight w (g :: P) := by
  let c' : V → ℝ := fun v => if v = e then 0 else c v
  have hc' : ∀ v, v ≠ e → c' v = c v := fun v hv => ite_eq_right hv
  have hS : ∀ v ∈ B, v ≠ e → v ∈ B.erase e := fun v h1 h2 => Finset.mem_erase.2 ⟨h2, h1⟩
  have e1 : ∑ v ∈ B, c' v = ∑ v ∈ B.erase e, c v := by
    rw [← Finset.add_sum_erase B c' he]
    have : c' e = 0 := ite_eq_left rfl
    rw [this, zero_add]
    exact Finset.sum_congr rfl fun v hv => hc' v (Finset.ne_of_mem_erase hv)
  rw [← e1]
  refine sparse_block hm hΛ hΛ3 hge hg he (fun a b h => (hw a b h).1) (ite_eq_left rfl) ?_ (fun a b h => ⟨h.1.ne, h.2.1, h.2.2⟩) ?_ ?_ ?_
    hl hch hall
  · intro z hz hze
    obtain ⟨y, h1, h2⟩ := hc.pay z (hS z hz hze)
    rw [hc' z hze, h2]; exact hw z y h1
  · intro a b h ha hb
    rw [hc' a ha, hc' b hb]
    exact hc.pair a (hS a h.2.1 ha) b (hS b h.2.2 hb) h
  · intro z h hz
    rw [hc' g hge]
    exact hc.first (hS g hg hge) z h hz
  · obtain ⟨y, h1, h2⟩ := hc.pay g (hS g hg hge)
    exact ⟨y, h1.2.2, h1.1.ne.symm, by rw [hc' g hge, h2]⟩

omit [DecidableEq V] in
/-- In a two-coloured graph a walk between nodes of one colour has an even number of links. -/
theorem branch_parity {R : V → V → Prop} {col : V → Bool} (h : ∀ a b, R a b → col a ≠ col b) (y : V) :
    ∀ (l : List V) (x : V), (x :: l).getLast? = some y → (x :: l).IsChain R →
      l.length % 2 = if col x = col y then 0 else 1
  | [], x, hl, _ => by
    obtain rfl : x = y := by simpa using hl
    simp
  | b :: l, x, hl, hc => by
    rw [List.getLast?_cons_cons] at hl
    have hc' := List.isChain_cons_cons.1 hc
    have h1 := branch_parity h y l b hl hc'.2
    have h2 := h x b hc'.1
    rw [List.length_cons]
    revert h1 h2
    cases col x <;> cases col b <;> cases col y <;> simp <;> omega

/-- Entry and exit different and not linked: the block is bipartite, with entry and exit on the same side, and has at least four nodes. -/
theorem branch_same (hk : BranchKind G B) (hg : g ∈ B) (he : e ∈ B) (hge : g ≠ e) (hna : ¬ G.Adj g e) :
    ∃ col : V → Bool, (∀ a b, BranchLink G B a b → col a ≠ col b) ∧ col g = col e ∧ 4 ≤ B.card ∧ B.card % 2 = 0 := by
  rcases hk with hk | ⟨col, hcol, hcard⟩
  · exact absurd (hk g hg e he hge) hna
  have hc : col g = col e := by
    by_contra h
    exact hna ((hcol g hg e he).2 h)
  have hs := branch_sides hcard g
  have h2 : ({g, e} : Finset V) ⊆ B.filter (fun v => col v = col g) := by
    intro z hz
    rcases Finset.mem_insert.1 hz with rfl | hz
    · exact Finset.mem_filter.2 ⟨hg, rfl⟩
    · rw [Finset.mem_singleton.1 hz]; exact Finset.mem_filter.2 ⟨he, hc.symm⟩
  have h3 := Finset.card_le_card h2
  rw [Finset.card_pair hge] at h3
  have h4 := Finset.card_filter_add_card_filter_not (s := B) (fun v => col v = col g)
  exact ⟨col, fun a b h => (hcol a h.2.1 b h.2.2).1 h.1, hc, by omega, by omega⟩

/-- **An open walk with an extra round trip**: entry and exit on the same side of a bipartite block, factor `(1 + 7Λ)/8`. -/
theorem branch_again (hm : 0 < m) (hΛ : 1 ≤ Λ)
    (hw : ∀ a b, BranchLink G B a b → m ≤ w s(a, b) ∧ w s(a, b) ≤ Λ * m) (hge : g ≠ e)
    {c : V → ℝ} (hc : BranchPaid G w B g e (B.erase e) c) (hg : g ∈ B) (he : e ∈ B) {b : V} (hb : BranchLink G B e b)
    {col : V → Bool} (hcol : ∀ a b, BranchLink G B a b → col a ≠ col b) (hcge : col g = col e) (h4 : 4 ≤ B.card)
    (h2 : B.card % 2 = 0) {P : List V} (hl : (g :: P).getLast? = some e)
    (hch : (g :: P).IsChain (BranchLink G B)) (hall : ∀ v, v ∈ g :: P ↔ v ∈ B) :
    ∑ v ∈ B.erase e, c v + w s(e, b) ≤ (1 + 7 * Λ) / 8 * walkWeight w (g :: P) := by
  have hcb : ∀ v ∈ B, v ≠ e → m ≤ c v ∧ c v ≤ Λ * m := by
    intro v hv hve
    obtain ⟨y, h1, h2⟩ := hc.pay v (Finset.mem_erase.2 ⟨hve, hv⟩)
    rw [h2]; exact hw v y h1
  let x : V → ℝ := fun z => if z ∈ B ∧ z ≠ e then c z - m else 0
  have xe : x e = 0 := by simp [x]
  have xn : ∀ z ∈ B, z ≠ e → x z = c z - m := fun z hz hze => ite_eq_left ⟨hz, hze⟩
  have x0 : ∀ z, 0 ≤ x z := by
    intro z
    by_cases hz : z ∈ B ∧ z ≠ e
    · rw [xn z hz.1 hz.2]; linarith [(hcb z hz.1 hz.2).1]
    · exact (ite_eq_right hz).ge
  have xsum : ∑ z ∈ B, x z = ∑ z ∈ B.erase e, c z - B.card * m + m := by
    rw [← Finset.add_sum_erase B x he, xe,
      Finset.sum_congr rfl (fun z hz => xn z (Finset.mem_of_mem_erase hz) (Finset.ne_of_mem_erase hz)),
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem he, nsmul_eq_mul, Nat.cast_sub (by omega)]
    push_cast; ring
  have hp : ∀ a b, BranchLink G B a b → x a + x b ≤ (Λ - 2) * m + 1 * w s(a, b) := by
    intro a b hab
    have h3 := (hw a b hab).1
    by_cases ha : a = e
    · have hb' : b ≠ e := fun h => hab.1.ne (ha.trans h.symm)
      rw [ha, xe, ← ha, xn b hab.2.2 hb']; linarith [(hcb b hab.2.2 hb').2]
    by_cases hb' : b = e
    · rw [hb', xe, ← hb', xn a hab.2.1 ha]; linarith [(hcb a hab.2.1 ha).2]
    rw [xn a hab.2.1 ha, xn b hab.2.2 hb']
    rcases hc.pair a (Finset.mem_erase.2 ⟨ha, hab.2.1⟩) b (Finset.mem_erase.2 ⟨hb', hab.2.2⟩) hab with h | h <;>
      linarith [(hcb a hab.2.1 ha).2, (hcb b hab.2.2 hb').2]
  have k0 := lowTheta_charge (f := fun e => (Λ - 2) * m + 1 * w e) hp e P g hl hch
  have k1 := lowTheta_sum_le x0 (g :: P)
  have hB : (g :: P).toFinset = B := by ext v; rw [List.mem_toFinset, hall]
  rw [hB, xsum] at k1
  rw [lowTheta_walkWeight_affine, xe, xn g hg hge] at k0
  have k2 := length_le_walkWeight (fun a b h => (hw a b h).1) (g :: P) (by simp) hch
  have hpar := branch_parity hcol e P g hl hch
  rw [ite_eq_left hcge] at hpar
  have hcard := List.toFinset_card_le (g :: P)
  rw [hB, List.length_cons] at hcard
  have hN : (B.card : ℝ) ≤ P.length := by exact_mod_cast (show B.card ≤ P.length by omega)
  have h4' : (4 : ℝ) ≤ B.card := by exact_mod_cast h4
  rw [List.length_cons] at k2
  push_cast at k2
  have hbw := (hw e b hb).2
  have hgw := (hcb g hg hge).2
  generalize walkWeight w (g :: P) = W at *
  generalize (P.length : ℝ) = N at *
  generalize (B.card : ℝ) = q at *
  have r1 : 0 ≤ Λ * (W - m * N) := mul_nonneg (by linarith) (by linarith)
  have r2 : 0 ≤ (N - q) * m := mul_nonneg (by linarith) hm.le
  have r3 : 0 ≤ (N - 4) * m := mul_nonneg (by linarith) hm.le
  have r4 : 0 ≤ (Λ - 1) * (W - 4 * m) := mul_nonneg (by linarith) (by linarith)
  nlinarith [r1, r2, r3, r4]

/-- **One block of the two kinds** with true weights in `[m, Λ m]`, `Λ ≤ 3`: ratio `(1 + Λ)/2` if entry and exit are equal or linked, and
`(1 + 7Λ)/8` in every case. -/
theorem branch_local (hk : BranchKind G B) (hg : g ∈ B) (he : e ∈ B) (hm : 0 < m) (hΛ : 1 ≤ Λ) (hΛ3 : Λ ≤ 3)
    (hw : ∀ a b, BranchLink G B a b → m ≤ w s(a, b) ∧ w s(a, b) ≤ Λ * m) {β : ℝ} (h1 : (1 + Λ) / 2 ≤ β)
    (h2 : g ≠ e → ¬ G.Adj g e → (1 + 7 * Λ) / 8 ≤ β) : BranchLocal G w B g e β := by
  intro l x hW
  have hS := hW.state hk hg he
  refine ⟨fun hx hno => ?_, fun hx hno => ?_, fun hx hcov P hl hch hall => ?_⟩
  · cases hS with
    | run S c H => exact (H.stuck hk he hx hno).1
    | done c hx' => exact absurd hx' hx
    | back c b hx' => exact absurd hx' hx
    | last c hge hna hb => exact hb.1.symm
    | again c b hx' => exact absurd hx' hx
  · cases hS with
    | run S c H => exact H.alone hk hx hno
    | done c hx' hc cost cov => exact cov
    | back c b hx' hge hna hb hbg hbl =>
      exact absurd (hno b hb.2.2 hbl (hx ▸ hb.1)) hb.1.ne.symm
    | last c hge hna hb hbg hc cost cov => exact cov
    | again c b hx' hge hna hb hc cost cov => exact cov
  · have hW0 : 0 ≤ walkWeight w (g :: P) := walkWeight_nonneg (fun a b h => hm.le.trans (hw a b h).1) _ hch
    have hβ : (1 + Λ) / 2 * walkWeight w (g :: P) ≤ β * walkWeight w (g :: P) := mul_le_mul_of_nonneg_right h1 hW0
    cases hS with
    | run S c H =>
      rw [H.cost, (H.at_exit hx).1, Finset.sum_empty]
      exact mul_nonneg (by linarith) hW0
    | done c hx' hc cost cov =>
      rw [cost]
      by_cases hge : g = e
      · rw [ite_eq_left hge] at hc ⊢
        rw [← hge] at hl
        exact (branch_closed hm hΛ hw hc hg hl hch hall).trans hβ
      · rw [ite_eq_right hge] at hc ⊢
        exact (branch_open hm hΛ hΛ3 hw hge hc hg he hl hch hall).trans hβ
    | back c b hx' hge hna hb hbg hbl => exact absurd (hcov b hb.2.2) hbl
    | last c hge hna hb => exact absurd hx hb.1.ne.symm
    | again c b hx' hge hna hb hc cost cov =>
      rw [cost]
      obtain ⟨col, q1, q2, q3, q4⟩ := branch_same hk hg he hge hna
      exact (branch_again hm hΛ hw hge hc hg he hb q1 q2 q3 q4 hl hch hall).trans (mul_le_mul_of_nonneg_right (h2 hge hna) hW0)

end Basic

end Local

/-! ## Trees of blocks -/

/-- **A layout of a graph as a tree of blocks**, seen from the start node: the number `par v` of the block through which `v` is
reached, the entry `gate j` of block `j` (its node nearest to the start), and a depth. -/
structure BranchLayout (n : ℕ) where
  par : Fin n → Fin n
  gate : Fin n → Fin n
  dep : Fin n → Fin n

/-- There are finitely many layouts. -/
theorem branchLayout_finite (n : ℕ) : Finite (BranchLayout n) :=
  Finite.of_injective (fun C : BranchLayout n => (C.par, C.gate, C.dep)) (by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl)

/-- The nodes of block `j`: its entry and the nodes that are reached through it. -/
def BranchLayout.block {n : ℕ} (C : BranchLayout n) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun v => C.par v = j ∨ v = C.gate j

/-- **The graph is a tree of blocks** with layout `C`, seen from `s`: every link lies in a block, two blocks share at most the entry of one
of them, and the entry of a block is nearer to `s` than its other nodes.  The block number of `s` stands for the single node `s`.
Any node may be the entry of any number of blocks; nothing is said about `t`. -/
structure BranchTree (K : Known) (C : BranchLayout K.n) : Prop where
  root : ∀ v, C.par v = C.par K.s → v = K.s
  gate_root : C.gate (C.par K.s) = K.s
  dep_gate : ∀ v, v ≠ K.s → C.dep (C.gate (C.par v)) < C.dep v
  link : ∀ a b, K.G.Adj a b → ∃ j, a ∈ C.block j ∧ b ∈ C.block j

/-- The projection to block `j`, with a bound on the number of steps towards `s`. -/
def branchUp {n : ℕ} (C : BranchLayout n) (s j : Fin n) : ℕ → Fin n → Fin n
  | 0, _ => C.gate j
  | k + 1, v => if C.par v = j then v else if v = s then C.gate j else branchUp C s j k (C.gate (C.par v))

/-- **The projection to block `j`**: a node of the block stays, every other node goes to the node of the block nearest to it. -/
def BranchLayout.proj {n : ℕ} (C : BranchLayout n) (s j v : Fin n) : Fin n := branchUp C s j n v

/-- **The exit of block `j`**: the node of the block nearest to `t`.  It is the entry if `t` is not behind the block. -/
def BranchLayout.exit {n : ℕ} (C : BranchLayout n) (s t j : Fin n) : Fin n := C.proj s j t

section Tree

variable {K : Known} {C : BranchLayout K.n}

/-- The nodes of a block. -/
theorem BranchLayout.mem_block {n : ℕ} {C : BranchLayout n} {j v : Fin n} : v ∈ C.block j ↔ C.par v = j ∨ v = C.gate j := by
  simp [BranchLayout.block]

/-- The entry lies in the block. -/
theorem BranchLayout.gate_mem {n : ℕ} (C : BranchLayout n) (j : Fin n) : C.gate j ∈ C.block j := C.mem_block.2 (Or.inr rfl)

/-- A node lies in its block. -/
theorem BranchLayout.par_mem {n : ℕ} (C : BranchLayout n) (v : Fin n) : v ∈ C.block (C.par v) := C.mem_block.2 (Or.inl rfl)

/-- Induction from `s` outwards. -/
theorem BranchTree.induct (hC : BranchTree K C) {p : Fin K.n → Prop}
    (h : ∀ v, (v ≠ K.s → p (C.gate (C.par v))) → p v) (v : Fin K.n) : p v := by
  suffices ∀ (k : ℕ) (v : Fin K.n), (C.dep v).val < k → p v from this _ v (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro v hv; omega
  | succ k ih =>
    intro v hv
    refine h v fun hs => ih _ ?_
    have := Fin.lt_def.1 (hC.dep_gate v hs)
    omega

/-- The bound on the number of steps does not matter. -/
theorem BranchTree.up_eq (hC : BranchTree K C) (j : Fin K.n) : ∀ (k k' : ℕ) (v : Fin K.n), (C.dep v).val < k → (C.dep v).val < k' →
    branchUp C K.s j k v = branchUp C K.s j k' v
  | 0, _, _, h, _ => by omega
  | _ + 1, 0, _, _, h => by omega
  | k + 1, k' + 1, v, h, h' => by
    simp only [branchUp]
    split_ifs with h1 h2
    · rfl
    · rfl
    · have := Fin.lt_def.1 (hC.dep_gate v h2)
      exact hC.up_eq j k k' _ (by omega) (by omega)

/-- One step of the projection. -/
theorem BranchTree.proj_eq (hC : BranchTree K C) (j v : Fin K.n) :
    C.proj K.s j v = if C.par v = j then v else if v = K.s then C.gate j else C.proj K.s j (C.gate (C.par v)) := by
  have hn := (C.dep v).isLt
  unfold BranchLayout.proj
  rw [hC.up_eq j K.n (K.n + 1) v hn (by omega)]
  rfl

/-- A node is its own projection to its block. -/
theorem BranchTree.proj_par (hC : BranchTree K C) (v : Fin K.n) : C.proj K.s (C.par v) v = v := by
  rw [hC.proj_eq, ite_eq_left rfl]

/-- A node whose block is not `j` has the projection of the entry of its block. -/
theorem BranchTree.proj_gate_par (hC : BranchTree K C) {j v : Fin K.n} (h : C.par v ≠ j) :
    C.proj K.s j v = C.proj K.s j (C.gate (C.par v)) := by
  by_cases hs : v = K.s
  · rw [hs, hC.gate_root]
  · rw [hC.proj_eq, ite_eq_right h, ite_eq_right hs]

/-- A node that is not deeper than the entry goes to the entry. -/
theorem BranchTree.proj_near (hC : BranchTree K C) (j : Fin K.n) : ∀ v, C.dep v ≤ C.dep (C.gate j) → C.proj K.s j v = C.gate j := by
  refine hC.induct fun v ih hv => ?_
  rw [hC.proj_eq]
  split_ifs with h1 h2
  · by_cases hs : v = K.s
    · rw [← h1, hs, hC.gate_root]
    · have := hC.dep_gate v hs
      rw [h1] at this
      exact absurd hv (not_le.2 this)
  · rfl
  · exact ih h2 ((hC.dep_gate v h2).le.trans hv)

/-- The entry stays. -/
theorem BranchTree.proj_gate (hC : BranchTree K C) (j : Fin K.n) : C.proj K.s j (C.gate j) = C.gate j :=
  hC.proj_near j _ le_rfl

/-- The nodes of the block stay. -/
theorem BranchTree.proj_self (hC : BranchTree K C) {j v : Fin K.n} (h : v ∈ C.block j) : C.proj K.s j v = v := by
  rcases C.mem_block.1 h with h | h
  · rw [← h]; exact hC.proj_par v
  · rw [h]; exact hC.proj_gate j

/-- The projection of `s` is the entry. -/
theorem BranchTree.proj_start (hC : BranchTree K C) (j : Fin K.n) : C.proj K.s j K.s = C.gate j := by
  rw [hC.proj_eq, ite_eq_left (c := K.s = K.s) rfl]
  split_ifs with h
  · rw [← h, hC.gate_root]
  · rfl

/-- The projection lies in the block. -/
theorem BranchTree.proj_mem (hC : BranchTree K C) (j : Fin K.n) : ∀ v, C.proj K.s j v ∈ C.block j := by
  refine hC.induct fun v ih => ?_
  rw [hC.proj_eq]
  split_ifs with h1 h2
  · rw [← h1]; exact C.par_mem v
  · exact C.gate_mem j
  · exact ih h2

/-- Another block goes to one node. -/
theorem BranchTree.proj_other (hC : BranchTree K C) {i j a b : Fin K.n} (hij : i ≠ j) (ha : a ∈ C.block i) (hb : b ∈ C.block i) :
    C.proj K.s j a = C.proj K.s j b := by
  have key : ∀ a ∈ C.block i, C.proj K.s j a = C.proj K.s j (C.gate i) := by
    intro a ha
    rcases C.mem_block.1 ha with h | h
    · rw [hC.proj_gate_par (by rwa [h]), h]
    · rw [h]
  rw [key a ha, key b hb]

/-- Two different nodes have at most one block in common. -/
theorem BranchTree.unique (hC : BranchTree K C) {i j a b : Fin K.n} (hab : a ≠ b) (h1 : a ∈ C.block i) (h2 : b ∈ C.block i)
    (h3 : a ∈ C.block j) (h4 : b ∈ C.block j) : i = j := by
  by_contra hij
  have := hC.proj_other hij h1 h2
  rw [hC.proj_self h3, hC.proj_self h4] at this
  exact hab this

/-- A node that is the entry of its own block is `s`. -/
theorem BranchTree.eq_start (hC : BranchTree K C) {v : Fin K.n} (h : C.gate (C.par v) = v) : v = K.s := by
  by_contra hs
  have := hC.dep_gate v hs
  rw [h] at this
  exact lt_irrefl _ this

/-- The exit lies in the block. -/
theorem BranchTree.exit_mem (hC : BranchTree K C) (j : Fin K.n) : C.exit K.s K.t j ∈ C.block j := hC.proj_mem j _

/-- The block number of `s` has no node but `s`. -/
theorem BranchTree.root_block (hC : BranchTree K C) {v : Fin K.n} (h : v ∈ C.block (C.par K.s)) : v = K.s := by
  rcases C.mem_block.1 h with h | h
  · exact hC.root v h
  · rw [h, hC.gate_root]

/-- **The way on**: if the robot leaves a block at `v ≠ t` on the way to `t`, then `v` is the entry of a block that leads on to `t`. -/
theorem BranchTree.way_on (hC : BranchTree K C) {v : Fin K.n} (hv : C.exit K.s K.t (C.par v) = v) (ht : v ≠ K.t) :
    ∃ j, C.gate j = v ∧ C.exit K.s K.t j ≠ v := by
  have key : ∀ u, C.proj K.s (C.par v) u = v → u = v ∨ ∃ j, C.gate j = v ∧ C.proj K.s j u ≠ v := by
    refine hC.induct fun u ih hu => ?_
    by_cases huv : u = v
    · exact Or.inl huv
    right
    by_cases hp : C.par u = C.par v
    · rw [hC.proj_eq, ite_eq_left hp] at hu
      exact absurd hu huv
    by_cases hs : u = K.s
    · rw [hs, hC.proj_start] at hu
      exact absurd (hs.trans (hC.eq_start hu).symm) huv
    rw [hC.proj_gate_par hp] at hu
    rcases ih hs hu with h | ⟨j, h1, h2⟩
    · exact ⟨C.par u, h, by rwa [hC.proj_par]⟩
    · refine ⟨j, h1, ?_⟩
      have : C.par u ≠ j := by
        rintro rfl
        exact h2 (by rw [h1] at h2 ⊢; rw [← h1]; exact hC.proj_gate _)
      rwa [hC.proj_gate_par this]
  exact (key K.t hv).resolve_left (Ne.symm ht)

end Tree

/-! ## The rule on a tree of blocks -/

/-- The unvisited neighbours of `x` in block `j`, other than the exit. -/
def branchNew (K : Known) (C : BranchLayout K.n) (h : List (Fin K.n)) (x j : Fin K.n) (y : Fin K.n) : Prop :=
  y ∉ h ∧ C.par y = j ∧ K.G.Adj x y ∧ y ≠ C.exit K.s K.t j

open Classical in
/-- **The choice in block `j`**, for a robot at `x`: the cheapest unvisited neighbour other than the exit; if there is none, the exit.
Only revealed weights are read. -/
noncomputable def branchPick (K : Known) (C : BranchLayout K.n) (v : View K) (x j : Fin K.n) : Fin K.n :=
  if h : (Finset.univ.filter (branchNew K C v.walk x j)).Nonempty then
    Classical.choose (Finset.exists_min_image _ (fun y => (v.revealed s(x, y)).getD 0) h)
  else C.exit K.s K.t j

open Classical in
/-- **The next node on a tree of blocks**, for a robot at `x`.  First the side branches at `x`: blocks with entry and exit `x` that are
not explored.  Then the block through which `x` was reached.  Then the block that leads on to `t`. -/
noncomputable def branchNextAt (K : Known) (C : BranchLayout K.n) (v : View K) (x : Fin K.n) : Fin K.n :=
  if h : ∃ j, C.gate j = x ∧ C.exit K.s K.t j = x ∧ ∃ y, branchNew K C v.walk x j y then branchPick K C v x (Classical.choose h)
  else if (∃ y, branchNew K C v.walk x (C.par x) y) ∨ x ≠ C.exit K.s K.t (C.par x) then branchPick K C v x (C.par x)
  else if h : ∃ j, C.gate j = x ∧ C.exit K.s K.t j ≠ x then branchPick K C v x (Classical.choose h)
  else x

/-- The next node for a robot that stands at the end of its walk. -/
noncomputable def branchNext (K : Known) (C : BranchLayout K.n) (v : View K) : Fin K.n :=
  branchNextAt K C v (v.walk.getLastD K.s)

/-- **A tree of blocks on which the block rule has ratio `β`**: every block has, for all weights inside the intervals. -/
structure BranchGood (K : Known) (C : BranchLayout K.n) (β : ℝ) : Prop where
  tree : BranchTree K C
  one_le : 1 ≤ β
  part : ∀ w : Sym2 (Fin K.n) → ℝ, (∀ e ∈ K.G.edgeSet, K.lo e ≤ w e ∧ w e ≤ K.hi e) → ∀ j,
    BranchLocal K.G w (C.block j) (C.gate j) (C.exit K.s K.t j) β

/-- **The invariant** for a robot at `x` after the walk `h`: there is a walk `L j` of the rule inside every block, which ends at the
projection of `x`; together they are the walk `h`.  Behind the robot all is explored: `side` for the side branches, `main` for the
blocks on the way to `t`. -/
structure BranchInv (I : Instance) (C : BranchLayout I.known.n) (h : List (Fin I.known.n)) (x : Fin I.known.n)
    (L : Fin I.known.n → List (Fin I.known.n)) : Prop where
  last : h.getLast? = some x
  walk : ∀ j, BranchWalk I.known.G I.w (C.block j) (C.gate j) (C.exit I.known.s I.known.t j) (L j) (C.proj I.known.s j x)
  mem : ∀ y, y ∈ h ↔ y ∈ L (C.par y)
  cost : walkWeight I.w h = ∑ j, walkWeight I.w (L j)
  len : h.length + I.known.n = 1 + ∑ j, (L j).length
  side : ∀ i, C.gate i ∈ h → C.exit I.known.s I.known.t i = C.gate i → (∀ z, C.par z = i → z ∈ h) ∨
    (C.proj I.known.s (C.par (C.gate i)) x = C.gate i ∧
      ∀ j, C.gate j = C.gate i → C.exit I.known.s I.known.t j ≠ C.gate j → C.proj I.known.s j x = C.gate j)
  main : ∀ j, C.proj I.known.s j x ≠ C.gate j → C.exit I.known.s I.known.t j ≠ C.gate j →
    ∀ z, C.par z = C.par (C.gate j) → z ∈ h

/-- A sum after one term has changed. -/
theorem branch_sum_update {ι α M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M] (F : α → M) (L : ι → α) (j : ι) (a : α) (q : M)
    (h : F a = F (L j) + q) : ∑ i, F (Function.update L j a i) = ∑ i, F (L i) + q := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase Finset.univ (fun i => F (L i)) (Finset.mem_univ j),
    Function.update_self, h, Finset.sum_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])]
  abel

section Rule

variable {I : Instance} {C : BranchLayout I.known.n} {h : List (Fin I.known.n)} {x : Fin I.known.n}
  {L : Fin I.known.n → List (Fin I.known.n)}

/-- The start. -/
theorem branchInv_start (hC : BranchTree I.known C) : BranchInv I C [I.known.s] I.known.s (fun j => [C.gate j]) where
  last := rfl
  walk := fun j => by rw [hC.proj_start]; exact .start
  mem := by
    intro y
    rw [List.mem_singleton, List.mem_singleton]
    constructor
    · rintro rfl; exact hC.gate_root.symm
    · exact fun h => hC.eq_start h.symm
  cost := by simp [walkWeight]
  len := by simp
  side := fun i hi _ => Or.inr (by
    rw [List.mem_singleton.1 hi]
    exact ⟨hC.proj_par _, fun j hj _ => by rw [hC.proj_start]⟩)
  main := fun j hj => absurd (hC.proj_start j) hj

/-- **One step** in block `j`.  If the robot leaves `x` in the block through which it came, or enters the block that leads on to `t`,
then the side branches at `x` are explored; in the second case the former block is explored too. -/
theorem BranchInv.step (hC : BranchTree I.known C) (H : BranchInv I C h x L) {j y : Fin I.known.n} (hx : x ∈ C.block j)
    (hs : BranchStep I.known.G I.w (C.block j) (C.exit I.known.s I.known.t j) (L j) x y)
    (h1 : C.par x = j ∨ C.exit I.known.s I.known.t j ≠ x →
      ∀ i, C.gate i = x → C.exit I.known.s I.known.t i = x → ∀ z, C.par z = i → z ∈ h)
    (h2 : C.gate j = x → C.exit I.known.s I.known.t j ≠ x → ∀ z, C.par z = C.par x → z ∈ h) :
    BranchInv I C (h ++ [y]) y (Function.update L j (L j ++ [y])) := by
  have hy : y ∈ C.block j := by
    rcases hs with hs | hs
    · exact hs.1
    · rw [hs.1]; exact hC.exit_mem j
  have pj : C.proj I.known.s j x = x := hC.proj_self hx
  have pj' : C.proj I.known.s j y = y := hC.proj_self hy
  have po : ∀ i, i ≠ j → C.proj I.known.s i y = C.proj I.known.s i x := fun i hi => hC.proj_other (Ne.symm hi) hy hx
  have hlast : (L j).getLast? = some x := by have := (H.walk j).last; rwa [pj] at this
  have mono : ∀ {z}, z ∈ h → z ∈ h ++ [y] := fun hz => List.mem_append_left _ hz
  refine ⟨by simp, fun i => ?_, fun z => ?_, ?_, ?_, fun i hi hei => ?_, fun i hi hei => ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [Function.update_self, pj']
      have := H.walk i
      rw [pj] at this
      exact .step this hs
    · rw [Function.update_of_ne hij, po i hij]; exact H.walk i
  · rw [List.mem_append, List.mem_singleton, H.mem]
    by_cases hz : C.par z = j
    · rw [hz, Function.update_self, List.mem_append, List.mem_singleton]
    · rw [Function.update_of_ne hz]
      refine ⟨fun h => h.elim id ?_, Or.inl⟩
      rintro rfl
      have h3 := (H.walk (C.par z)).last
      rw [← po _ hz, hC.proj_par] at h3
      exact List.mem_of_getLast? h3
  · rw [branch_walkWeight_concat I.w y h x H.last, H.cost]
    exact (branch_sum_update (walkWeight I.w) L j _ _ (branch_walkWeight_concat I.w y _ x hlast)).symm
  · have := branch_sum_update List.length L j (L j ++ [y]) 1 (by simp)
    rw [this, List.length_append, List.length_singleton]
    have := H.len
    omega
  · by_cases hyi : y = C.gate i
    · right
      rw [← hyi]
      exact ⟨hC.proj_par y, fun j' hj' _ => by rw [← hj']; exact hC.proj_gate j'⟩
    have hih : C.gate i ∈ h := (List.mem_append.1 hi).resolve_right (fun h => hyi (List.mem_singleton.1 h).symm)
    rcases H.side i hih hei with hf | ⟨ha, hb⟩
    · exact Or.inl fun z hz => mono (hf z hz)
    by_cases hxi : x = C.gate i
    · by_cases hcase : C.par x = j ∨ C.exit I.known.s I.known.t j ≠ x
      · exact Or.inl fun z hz => mono (h1 hcase i hxi.symm (hei.trans hxi.symm) z hz)
      · push Not at hcase
        right
        refine ⟨?_, fun j' hj' hj'e => ?_⟩
        · rw [po _ (by rw [← hxi]; exact hcase.1)]; exact ha
        · rw [po _ (fun h => hj'e (by rw [hj', ← hxi, h]; exact hcase.2))]; exact hb j' hj' hj'e
    · right
      refine ⟨?_, fun j' hj' hj'e => ?_⟩
      · rw [po _ (fun h => hxi (by rw [h, pj] at ha; exact ha))]; exact ha
      · have h3 := hb j' hj' hj'e
        rw [po _ (fun h => hxi (by rw [h, pj] at h3; rw [h3, ← h, hj']))]; exact h3
  · by_cases hold : C.proj I.known.s i x = C.gate i
    · have hij : i = j := by
        by_contra hij
        exact hi (by rw [po i hij, hold])
      subst hij
      rw [pj] at hold
      rw [← hold]
      exact fun z hz => mono (h2 hold.symm (by rwa [hold]) z hz)
    · exact fun z hz => mono (H.main i hold hei z hz)

/-- Nodes with block number `j` are visited when the walk in block `j` has visited them. -/
theorem BranchInv.unseen (H : BranchInv I C h x L) {j z : Fin I.known.n} (hz : z ∈ C.block j) (hzl : z ∉ L j) :
    z ∉ h ∧ C.par z = j := by
  rcases C.mem_block.1 hz with h1 | h1
  · exact ⟨fun h2 => hzl (by rw [← h1]; exact (H.mem z).1 h2), h1⟩
  · exact absurd (h1 ▸ (H.walk j).entry) hzl

/-- A block without new neighbours is explored when the robot is at its exit. -/
theorem BranchInv.explored {β : ℝ} (hG : BranchGood I.known C β) (H : BranchInv I C h x L) {j : Fin I.known.n} (hx : x ∈ C.block j)
    (hxe : x = C.exit I.known.s I.known.t j) (hno : ¬ ∃ y, branchNew I.known C h x j y) : ∀ z, C.par z = j → z ∈ h := by
  intro z hz
  have hW := H.walk j
  rw [hG.tree.proj_self hx] at hW
  rw [H.mem, hz]
  refine (hG.part I.w I.w_mem j _ _ hW).2.1 hxe (fun u hu hul ha => ?_) z (C.mem_block.2 (Or.inl hz))
  by_contra hue
  obtain ⟨h1, h2⟩ := H.unseen hu hul
  exact hno ⟨u, h1, h2, ha, hue⟩

/-- The choice in a block is a move of the rule inside this block. -/
theorem branchPick_step {β : ℝ} (hG : BranchGood I.known C β) (H : BranchInv I C h x L) {j : Fin I.known.n} (hx : x ∈ C.block j)
    (hyp : (∃ y, branchNew I.known C h x j y) ∨ x ≠ C.exit I.known.s I.known.t j) :
    I.known.G.Adj x (branchPick I.known C (view I h) x j) ∧
      BranchStep I.known.G I.w (C.block j) (C.exit I.known.s I.known.t j) (L j) x (branchPick I.known C (view I h) x j) := by
  classical
  have hxh : x ∈ h := List.mem_of_getLast? H.last
  have hrev : ∀ y, ((view I h).revealed s(x, y)).getD 0 = I.w s(x, y) := by
    intro y
    show (revealed I h s(x, y)).getD 0 = _
    unfold revealed
    rw [ite_eq_left ⟨x, hxh, by simp⟩]
    rfl
  have hW := H.walk j
  rw [hG.tree.proj_self hx] at hW
  by_cases hU : (Finset.univ.filter (branchNew I.known C (view I h).walk x j)).Nonempty
  · have hdef : branchPick I.known C (view I h) x j = _ := dite_eq_left hU
    have hspec := Classical.choose_spec (Finset.exists_min_image _ (fun y => ((view I h).revealed s(x, y)).getD 0) hU)
    rw [← hdef] at hspec
    generalize branchPick I.known C (view I h) x j = y at *
    obtain ⟨hm, hmin⟩ := hspec
    obtain ⟨-, m1, m2, m3, m4⟩ := Finset.mem_filter.1 hm
    refine ⟨m3, Or.inl ⟨C.mem_block.2 (Or.inl m2), fun hy => m1 ((H.mem y).2 (by rwa [m2])), m4, m3, fun z hz hzl hze ha => ?_⟩⟩
    obtain ⟨h1, h2⟩ := H.unseen hz hzl
    have := hmin z (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2, ha, hze⟩)
    simpa only [hrev] using this
  · have hdef : branchPick I.known C (view I h) x j = C.exit I.known.s I.known.t j := dite_eq_right hU
    have hno : ¬ ∃ y, branchNew I.known C h x j y := fun ⟨y, hy⟩ => hU ⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩⟩
    have hxe := hyp.resolve_left hno
    have hno' : ∀ z ∈ C.block j, z ∉ L j → I.known.G.Adj x z → z = C.exit I.known.s I.known.t j := by
      intro u hu hul ha
      by_contra hue
      obtain ⟨h1, h2⟩ := H.unseen hu hul
      exact hno ⟨u, h1, h2, ha, hue⟩
    rw [hdef]
    exact ⟨(hG.part I.w I.w_mem j _ _ hW).1 hxe hno', Or.inr ⟨rfl, hxe, hno'⟩⟩

/-- **The rule is never stuck**: it moves and keeps the invariant, or everything is explored and the robot is at `t`. -/
theorem branchNext_step {β : ℝ} (hG : BranchGood I.known C β) (H : BranchInv I C h x L) :
    (I.known.G.Adj x (branchNext I.known C (view I h)) ∧
      ∃ L', BranchInv I C (h ++ [branchNext I.known C (view I h)]) (branchNext I.known C (view I h)) L') ∨
      Done I.known h := by
  classical
  have hC := hG.tree
  have hl : (view I h).walk.getLastD I.known.s = x := by
    show h.getLastD I.known.s = x
    rw [List.getLastD_eq_getLast?, H.last]; rfl
  have hdef : branchNext I.known C (view I h) = branchNextAt I.known C (view I h) x := by
    unfold branchNext
    rw [hl]
  rw [hdef]
  have hxpar := C.par_mem x
  -- the block of `s` has no other node
  have hroot : ∀ {j}, C.gate j = x → C.par x = j → x = I.known.s := fun h1 h2 => hC.eq_start (by rw [h2, h1])
  by_cases c1 : ∃ j, C.gate j = x ∧ C.exit I.known.s I.known.t j = x ∧ ∃ y, branchNew I.known C (view I h).walk x j y
  · left
    have e1 : branchNextAt I.known C (view I h) x = branchPick I.known C (view I h) x (Classical.choose c1) := dite_eq_left c1
    rw [e1]
    obtain ⟨g1, g2, g3⟩ := Classical.choose_spec c1
    generalize Classical.choose c1 = j at *
    have hxj : x ∈ C.block j := C.mem_block.2 (Or.inr g1.symm)
    obtain ⟨r1, r2⟩ := branchPick_step hG H hxj (Or.inl g3)
    refine ⟨r1, _, H.step hC hxj r2 (fun hor => ?_) (fun _ h => absurd g2 h)⟩
    rcases hor with hor | hor
    · exfalso
      have hxs := hroot g1 hor
      obtain ⟨y, -, y2, y3, -⟩ := g3
      have : y = I.known.s := hC.root y (by rw [y2, ← hor, hxs])
      exact y3.ne (hxs.trans this.symm)
    · exact absurd g2 hor
  have hsides : ∀ i, C.gate i = x → C.exit I.known.s I.known.t i = x → ∀ z, C.par z = i → z ∈ h := by
    intro i hi hei
    exact H.explored hG (C.mem_block.2 (Or.inr hi.symm)) hei.symm (fun hy => c1 ⟨i, hi, hei, hy⟩)
  have e1 : branchNextAt I.known C (view I h) x = _ := dite_eq_right c1
  by_cases c2 : (∃ y, branchNew I.known C (view I h).walk x (C.par x) y) ∨ x ≠ C.exit I.known.s I.known.t (C.par x)
  · left
    rw [e1, ite_eq_left c2]
    obtain ⟨r1, r2⟩ := branchPick_step hG H hxpar c2
    refine ⟨r1, _, H.step hC hxpar r2 (fun _ => hsides) (fun g1 g2 => ?_)⟩
    have hxs := hroot g1 rfl
    have := hC.exit_mem (C.par x)
    rw [hxs] at this
    exact absurd (by rw [hxs]; exact hC.root_block this) g2
  rw [ite_eq_right c2] at e1
  push Not at c2
  have hpar : ∀ z, C.par z = C.par x → z ∈ h :=
    H.explored hG hxpar c2.2 (fun ⟨y, hy⟩ => c2.1 y hy)
  by_cases c3 : ∃ j, C.gate j = x ∧ C.exit I.known.s I.known.t j ≠ x
  · left
    rw [e1, dite_eq_left c3]
    obtain ⟨g1, g2⟩ := Classical.choose_spec c3
    generalize Classical.choose c3 = j at *
    have hxj : x ∈ C.block j := C.mem_block.2 (Or.inr g1.symm)
    obtain ⟨r1, r2⟩ := branchPick_step hG H hxj (Or.inr (Ne.symm g2))
    exact ⟨r1, _, H.step hC hxj r2 (fun _ => hsides) (fun _ _ => hpar)⟩
  right
  have hxt : x = I.known.t := by
    by_contra hne
    exact c3 (hC.way_on c2.2.symm hne)
  refine ⟨hl.trans hxt, hC.induct fun y ih => ?_⟩
  by_cases hys : y = I.known.s
  · rw [hys, H.mem]
    have := (H.walk (C.par I.known.s)).entry
    rwa [hC.gate_root] at this
  have hv := ih hys
  by_cases hei : C.exit I.known.s I.known.t (C.par y) = C.gate (C.par y)
  · rcases H.side _ hv hei with hf | ⟨ha, hb⟩
    · exact hf y rfl
    by_cases hvt : C.gate (C.par y) = I.known.t
    · exact hsides _ (hvt.trans hxt.symm) (hei.trans (hvt.trans hxt.symm)) y rfl
    · exfalso
      rw [hxt] at ha hb
      obtain ⟨j, j1, j2⟩ := hC.way_on ha hvt
      exact j2 ((hb j j1 (by rwa [j1])).trans j1)
  · have hu : C.par (C.exit I.known.s I.known.t (C.par y)) = C.par y :=
      (C.mem_block.1 (hC.exit_mem (C.par y))).resolve_right hei
    by_cases hut : C.exit I.known.s I.known.t (C.par y) = I.known.t
    · exact hpar y (by rw [hxt, ← hut, hu])
    · obtain ⟨j, j1, j2⟩ := hC.way_on (v := C.exit I.known.s I.known.t (C.par y)) (by rw [hu]) hut
      refine H.main j ?_ (by rwa [j1]) y (by rw [j1, hu])
      rw [hxt, j1]
      exact j2

/-- `A` follows the rule for the layout `C` on the instance `I`. -/
def BranchFollows (A : Algorithm) (I : Instance) (C : BranchLayout I.known.n) : Prop :=
  ∀ v, A.next I.known v = branchNext I.known C v

/-- Until the exploration is over the invariant holds and the robot moves at every step. -/
theorem branch_run_inv {A : Algorithm} {β : ℝ} (hG : BranchGood I.known C β) (hA : BranchFollows A I C) :
    ∀ k, (∀ j < k, ¬ Done I.known (run A I j)) → ∃ x L, BranchInv I C (run A I k) x L ∧ (run A I k).length = k + 1
  | 0, _ => ⟨_, _, branchInv_start hG.tree, rfl⟩
  | k + 1, hk => by
    obtain ⟨x, L, H, h2⟩ := branch_run_inv hG hA k (fun j hj => hk j (by omega))
    obtain ⟨r1, L', r2⟩ := (branchNext_step hG H).resolve_right (hk k (by omega))
    have hl : (run A I k).getLastD I.known.s = x := by rw [List.getLastD_eq_getLast?, H.last]; rfl
    have hrun : run A I (k + 1) = run A I k ++ [branchNext I.known C (view I (run A I k))] := by
      simp only [run]
      rw [hA, hl, ite_eq_left r1]
    rw [hrun]
    exact ⟨_, L', r2, by simp [h2]⟩

/-- **The rule explores every tree of blocks.** -/
theorem branch_follows_solves {A : Algorithm} {β : ℝ} (hG : BranchGood I.known C β) (hA : BranchFollows A I C) : Solves A I := by
  by_contra hns
  obtain ⟨x, L, H, h2⟩ := branch_run_inv hG hA (I.known.n * (2 * I.known.n) + 1) (fun j _ hj => hns ⟨j, hj⟩)
  have h3 : ∑ j, (L j).length ≤ ∑ _j : Fin I.known.n, 2 * I.known.n := by
    refine Finset.sum_le_sum fun j _ => ?_
    have h4 := (H.walk j).short
    have h5 := Finset.card_le_univ (L j).toFinset
    rw [Fintype.card_fin] at h5
    omega
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
  have := H.len
  omega

/-- The weight of a link if it lies in block `j`, and `0` otherwise. -/
noncomputable def branchPart {n : ℕ} (C : BranchLayout n) (w : Sym2 (Fin n) → ℝ) (j : Fin n) (e : Sym2 (Fin n)) : ℝ :=
  open Classical in if ∀ v ∈ e, v ∈ C.block j then w e else 0

/-- The part of a link, by its two ends. -/
theorem branchPart_mk {n : ℕ} (C : BranchLayout n) (w : Sym2 (Fin n) → ℝ) (j a b : Fin n) :
    branchPart C w j s(a, b) = if a ∈ C.block j ∧ b ∈ C.block j then w s(a, b) else 0 := by
  unfold branchPart
  simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]

/-- **Composition**: if the block rule has ratio at most `β` in every block, it has ratio at most `β` on the tree of blocks. -/
theorem branch_follows_ratio {A : Algorithm} {β : ℝ} (hG : BranchGood I.known C β) (hA : BranchFollows A I C) : ratio A I ≤ β := by
  classical
  have hC := hG.tree
  have hs : ∃ k, Done I.known (run A I k) := branch_follows_solves hG hA
  have hD := Nat.find_spec hs
  obtain ⟨x, L, H, -⟩ := branch_run_inv hG hA (Nat.find hs) (fun j hj => Nat.find_min hs hj)
  have htr : travelled A I = walkWeight I.w (run A I (Nat.find hs)) := by
    unfold travelled
    rw [dite_eq_left hs]
  generalize run A I (Nat.find hs) = h at *
  obtain ⟨hlast, hall⟩ := hD
  obtain rfl : x = I.known.t := by
    rw [List.getLastD_eq_getLast?, H.last] at hlast
    exact hlast
  refine lowTheta_ratio_of_tours (by linarith [hG.one_le]) (fun P hP => ?_)
  obtain ⟨l, rfl, -⟩ := lowTheta_tour_cons hP
  obtain ⟨-, ht, hc, hallP⟩ := hP
  have hwpos : ∀ a b, I.known.G.Adj a b → 0 < I.w s(a, b) := weight_pos I
  have hpart0 : ∀ j a b, I.known.G.Adj a b → 0 ≤ branchPart C I.w j s(a, b) := by
    intro j a b hab
    rw [branchPart_mk]
    split_ifs
    · exact (hwpos a b hab).le
    · exact le_rfl
  have hsplit : ∑ j, walkWeight (branchPart C I.w j) (I.known.s :: l) ≤ walkWeight I.w (I.known.s :: l) := by
    rw [← sparse_walkWeight_sum]
    refine (walkWeight_le_mul (c := 1) (fun a b (hab : I.known.G.Adj a b) => ?_) _ hc).trans (one_mul _).le
    rw [one_mul]
    obtain ⟨i, ha, hb⟩ := hC.link a b hab
    rw [Finset.sum_eq_single i]
    · rw [branchPart_mk, ite_eq_left ⟨ha, hb⟩]
    · intro j _ hj
      rw [branchPart_mk, ite_eq_right]
      exact fun h => hj (hC.unique hab.ne h.1 h.2 ha hb)
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [htr, H.cost]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsplit (by linarith [hG.one_le]))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hproj : ∀ a b, I.known.G.Adj a b → C.proj I.known.s j a ≠ C.proj I.known.s j b →
      BranchLink I.known.G (C.block j) (C.proj I.known.s j a) (C.proj I.known.s j b) ∧
        I.w s(C.proj I.known.s j a, C.proj I.known.s j b) ≤ branchPart C I.w j s(a, b) := by
    intro a b hab hne
    obtain ⟨i, ha, hb⟩ := hC.link a b hab
    obtain rfl : i = j := by
      by_contra hij
      exact hne (hC.proj_other hij ha hb)
    rw [hC.proj_self ha, hC.proj_self hb, branchPart_mk, ite_eq_left ⟨ha, hb⟩]
    exact ⟨⟨hab, ha, hb⟩, le_rfl⟩
  obtain ⟨l', q1, q2, q3, q4, q5⟩ := sparse_project (hpart0 j) hproj I.known.t l I.known.s ht hc
  rw [hC.proj_start] at q1 q2 q3 q4 q5
  refine le_trans ((hG.part I.w I.w_mem j _ _ (H.walk j)).2.2 rfl (fun z hz => ?_) l' q1 q2 fun v => ⟨fun hv => ?_, fun hv => ?_⟩)
    (mul_le_mul_of_nonneg_left q5 (by linarith [hG.one_le]))
  · by_contra hzl
    exact (H.unseen hz hzl).1 (hall z)
  · obtain ⟨u, rfl⟩ := q4 v hv
    exact hC.proj_mem j u
  · have := q3 v (hallP v)
    rwa [hC.proj_self hv] at this

end Rule

/-! ## One rule for all instances -/

/-- Among all layouts and bounds of a graph there is a least bound. -/
theorem branch_exists_best {K : Known} (h : ∃ C β, BranchGood K C β) :
    ∃ C β, BranchGood K C β ∧ ∀ C' β', BranchGood K C' β' → β ≤ β' := by
  classical
  have := branchLayout_finite K.n
  let g : BranchLayout K.n → ℝ := fun C => sInf {β | BranchGood K C β}
  have hbdd : ∀ C, BddBelow {β | BranchGood K C β} := fun C => ⟨1, fun β h => h.one_le⟩
  have hg : ∀ C, (∃ β, BranchGood K C β) → BranchGood K C (g C) := by
    rintro C ⟨β, hC⟩
    have hne : {β | BranchGood K C β}.Nonempty := ⟨β, hC⟩
    refine ⟨hC.tree, le_csInf hne fun β h => h.one_le, fun w hw j l x hW => ?_⟩
    obtain ⟨p1, p2, p3⟩ := hC.part w hw j l x hW
    refine ⟨p1, p2, fun hx hcov P hl hch hall => ?_⟩
    have hW0 : 0 ≤ walkWeight w (C.gate j :: P) := walkWeight_nonneg (fun a b h => by
      have he := (SimpleGraph.mem_edgeSet K.G).2 h.1
      exact (K.lo_pos _ he).le.trans (hw _ he).1) _ hch
    rcases hW0.eq_or_lt with h0 | h0
    · have := p3 hx hcov P hl hch hall
      rw [← h0, mul_zero] at this ⊢
      exact this
    · rw [← div_le_iff₀ h0]
      exact le_csInf hne fun β' h => (div_le_iff₀ h0).2 ((h.part w hw j l x hW).2.2 hx hcov P hl hch hall)
  obtain ⟨C₀, β₀, h₀⟩ := h
  obtain ⟨C, hC, hmin⟩ := Set.exists_min_image {C | ∃ β, BranchGood K C β} g (Set.toFinite _) ⟨C₀, β₀, h₀⟩
  exact ⟨C, g C, hg C hC, fun C' β' h' => (hmin C' ⟨β', h'⟩).trans (csInf_le (hbdd C') h')⟩

/-- A layout with its least bound, at most `ϑ`. -/
def BranchBest (K : Known) (q : BranchLayout K.n × ℝ) : Prop :=
  BranchGood K q.1 q.2 ∧ (∀ C' β', BranchGood K C' β' → q.2 ≤ β') ∧ q.2 ≤ K.vartheta

open Classical in
/-- **The rule**: if the graph is a tree of blocks with a bound at most `ϑ`, the block rule for a layout with the least bound; on all
other instances the rule `sparseRule`. -/
noncomputable def branchesRule : Algorithm where
  next K v := if h : ∃ q, BranchBest K q then branchNext K (Classical.choose h).1 v else sparseRule.next K v

/-- On every instance the rule is the block rule for a best layout, or walks as `sparseRule`. -/
theorem branchesRule_cases (I : Instance) :
    (∃ q, BranchBest I.known q ∧ BranchFollows branchesRule I q.1) ∨
      ((¬ ∃ q, BranchBest I.known q) ∧ run branchesRule I = run sparseRule I) := by
  by_cases h : ∃ q, BranchBest I.known q
  · exact Or.inl ⟨_, Classical.choose_spec h, fun v => by simp only [branchesRule]; exact dite_eq_left h⟩
  · exact Or.inr ⟨h, lowTheta_run_eq (fun v => by simp only [branchesRule]; exact dite_eq_right h)⟩

/-- **The rule explores every instance.** -/
theorem branchesRule_solves (I : Instance) : Solves branchesRule I := by
  rcases branchesRule_cases I with ⟨q, hq, h⟩ | ⟨-, h⟩
  · exact branch_follows_solves hq.1 h
  · exact (lowTheta_same h).1.2 (sparseRule_solves I)

/-- **The rule has ratio at most `ϑ` on every instance.** -/
theorem branchesRule_ratio_le_vartheta (I : Instance) : ratio branchesRule I ≤ I.known.vartheta := by
  rcases branchesRule_cases I with ⟨q, hq, h⟩ | ⟨-, h⟩
  · exact (branch_follows_ratio hq.1 h).trans hq.2.2
  · rw [(lowTheta_same h).2]; exact sparseRule_ratio_le_vartheta I

/-- **The rule keeps every bound of a tree of blocks.** -/
theorem branchesRule_ratio_le {I : Instance} {C : BranchLayout I.known.n} {β : ℝ} (hG : BranchGood I.known C β) :
    ratio branchesRule I ≤ β := by
  rcases branchesRule_cases I with ⟨q, hq, h⟩ | ⟨h0, -⟩
  · exact (branch_follows_ratio hq.1 h).trans (hq.2.1 C β hG)
  · refine (branchesRule_ratio_le_vartheta I).trans (le_of_lt ?_)
    by_contra hc
    obtain ⟨C', β', h1, h2⟩ := branch_exists_best ⟨C, β, hG⟩
    exact h0 ⟨(C', β'), h1, h2, (h2 C β hG).trans (not_lt.1 hc)⟩

/-! ## Trees of complete and complete bipartite blocks -/

/-- **The class**: a tree of blocks, each complete or complete bipartite with equal sides; inside one block all announced intervals lie
within the factor `Λ`, unless the block is a single link.  Different blocks are not compared. -/
structure BranchBlocks (K : Known) (C : BranchLayout K.n) (Λ : ℝ) : Prop where
  tree : BranchTree K C
  one_le : 1 ≤ Λ
  kind : ∀ j, BranchKind K.G (C.block j)
  band : ∀ j, (C.block j).card ≤ 2 ∨ ∀ a b a' b', BranchLink K.G (C.block j) a b → BranchLink K.G (C.block j) a' b' →
    K.hi s(a, b) ≤ Λ * K.lo s(a', b')

/-- The bounds of the class. -/
theorem BranchBlocks.good {K : Known} {C : BranchLayout K.n} {Λ β : ℝ} (hB : BranchBlocks K C Λ) (h3 : Λ ≤ 3) (h1 : (1 + Λ) / 2 ≤ β)
    (h2 : ∀ j, C.gate j ≠ C.exit K.s K.t j → ¬ K.G.Adj (C.gate j) (C.exit K.s K.t j) → (1 + 7 * Λ) / 8 ≤ β) :
    BranchGood K C β := by
  classical
  have hΛ := hB.one_le
  refine ⟨hB.tree, by linarith, fun w hw j => ?_⟩
  have hg := C.gate_mem j
  have he := hB.tree.exit_mem j
  have hpos : ∀ a b, BranchLink K.G (C.block j) a b → 0 < w s(a, b) := fun a b h => by
    have h' := (SimpleGraph.mem_edgeSet K.G).2 h.1
    exact (K.lo_pos _ h').trans_le (hw _ h').1
  -- from a comparison of any two links to a band
  have key : ∀ Λ', 1 ≤ Λ' → Λ' ≤ Λ → (∀ a b a' b', BranchLink K.G (C.block j) a b → BranchLink K.G (C.block j) a' b' →
      w s(a, b) ≤ Λ' * w s(a', b')) →
      BranchLocal K.G w (C.block j) (C.gate j) (C.exit K.s K.t j) β := by
    intro Λ' hΛ1 hΛ2 hcmp
    obtain ⟨m, hm, hmw⟩ : ∃ m : ℝ, 0 < m ∧ ∀ a b, BranchLink K.G (C.block j) a b → m ≤ w s(a, b) ∧ w s(a, b) ≤ Λ' * m := by
      by_cases hne : ∃ p : Fin K.n × Fin K.n, BranchLink K.G (C.block j) p.1 p.2
      · obtain ⟨p, hp⟩ := hne
        obtain ⟨q, hq, hmin⟩ := Finset.exists_min_image
          (Finset.univ.filter fun p : Fin K.n × Fin K.n => BranchLink K.G (C.block j) p.1 p.2) (fun p => w s(p.1, p.2))
          ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
        have hq' := (Finset.mem_filter.1 hq).2
        exact ⟨w s(q.1, q.2), hpos _ _ hq', fun a b h =>
          ⟨hmin (a, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩), hcmp a b q.1 q.2 h hq'⟩⟩
      · exact ⟨1, one_pos, fun a b h => absurd ⟨(a, b), h⟩ hne⟩
    exact branch_local (hB.kind j) hg he hm hΛ1 (hΛ2.trans h3) hmw (by linarith) (fun q1 q2 => by linarith [h2 j q1 q2])
  rcases hB.band j with hcard | hband
  · refine key 1 le_rfl hΛ fun a b a' b' h h' => ?_
    rw [one_mul]
    have hsub : ({a, b} : Finset (Fin K.n)) = C.block j := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset h.2.1 (Finset.singleton_subset_iff.2 h.2.2)) (by rw [Finset.card_pair h.1.ne]; exact hcard)
    have ha' := h'.2.1
    have hb' := h'.2.2
    rw [← hsub, Finset.mem_insert, Finset.mem_singleton] at ha' hb'
    have hne := h'.1.ne
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd rfl hne
    · exact le_rfl
    · rw [Sym2.eq_swap]
    · exact absurd rfl hne
  · refine key Λ hΛ le_rfl fun a b a' b' h h' => ?_
    have e1 := (SimpleGraph.mem_edgeSet K.G).2 h.1
    have e2 := (SimpleGraph.mem_edgeSet K.G).2 h'.1
    exact ((hw _ e1).2.trans (hband a b a' b' h h')).trans (mul_le_mul_of_nonneg_left (hw _ e2).1 (by linarith))

/-- **Ratio at most `(1 + 7Λ)/8`** on every tree of complete and balanced complete bipartite blocks with factor `Λ ≤ 3`, for every `s` and
`t`. -/
theorem branchesRule_blocks {I : Instance} {C : BranchLayout I.known.n} {Λ : ℝ} (hB : BranchBlocks I.known C Λ) (h3 : Λ ≤ 3) :
    ratio branchesRule I ≤ (1 + 7 * Λ) / 8 :=
  branchesRule_ratio_le (hB.good h3 (by linarith [hB.one_le]) fun _ _ _ => le_rfl)

/-- **Ratio at most `(1 + Λ)/2`** if in every block entry and exit are equal or linked: so always if all blocks are complete, and if
`t` lies behind no bipartite block that is left on the side on which it was entered. -/
theorem branchesRule_blocks_linked {I : Instance} {C : BranchLayout I.known.n} {Λ : ℝ} (hB : BranchBlocks I.known C Λ) (h3 : Λ ≤ 3)
    (hl : ∀ j, C.gate j = C.exit I.known.s I.known.t j ∨ I.known.G.Adj (C.gate j) (C.exit I.known.s I.known.t j)) :
    ratio branchesRule I ≤ (1 + Λ) / 2 :=
  branchesRule_ratio_le (hB.good h3 le_rfl fun j h1 h2 => absurd (hl j) (by tauto))

/-- **Below `min(ϑ, 2)`** on the class, for `Λ < 15/7` and `7Λ < 8ϑ - 1`. -/
theorem branchesRule_lt {I : Instance} {C : BranchLayout I.known.n} {Λ : ℝ} (hB : BranchBlocks I.known C Λ) (h2 : Λ < 15 / 7)
    (hθ : 7 * Λ < 8 * I.known.vartheta - 1) :
    ratio branchesRule I ≤ (1 + 7 * Λ) / 8 ∧ (1 + 7 * Λ) / 8 < min I.known.vartheta 2 :=
  ⟨branchesRule_blocks hB (by linarith), lt_min (by linarith) (by linarith)⟩

/-- **One interval for all links**: on every tree of complete and balanced complete bipartite blocks, for every `s` and `t`, the ratio
is at most `(1 + 7ϑ)/8 < min(ϑ, 2)` if `1 < ϑ < 15/7`. -/
theorem branchesRule_uniform {I : Instance} {C : BranchLayout I.known.n} (hC : BranchTree I.known C)
    (hk : ∀ j, BranchKind I.known.G (C.block j)) {ℓ : ℝ}
    (hu : ∀ e ∈ I.known.G.edgeSet, I.known.lo e = ℓ ∧ I.known.hi e = I.known.vartheta * ℓ)
    (h1 : 1 < I.known.vartheta) (h2 : I.known.vartheta < 15 / 7) :
    ratio branchesRule I ≤ (1 + 7 * I.known.vartheta) / 8 ∧ (1 + 7 * I.known.vartheta) / 8 < min I.known.vartheta 2 := by
  refine branchesRule_lt ⟨hC, h1.le, hk, fun j => Or.inr fun a b a' b' h h' => ?_⟩ h2 (by linarith)
  rw [(hu _ ((SimpleGraph.mem_edgeSet _).2 h.1)).2, (hu _ ((SimpleGraph.mem_edgeSet _).2 h'.1)).1]

/-! ## Two families with side branches everywhere -/

/-- Node `v` lies in block `j`: it is the entry `f j`, or one of the `k` new nodes `k j + 1, …, k j + k`. -/
def BranchIn (k : ℕ) (f : ℕ → ℕ) (j v : ℕ) : Prop := v = f j ∨ (k * j < v ∧ v ≤ k * j + k)

/-- The place of a node in block `j`; the entry has place `0`. -/
def branchPos (k : ℕ) (f : ℕ → ℕ) (j v : ℕ) : ℕ := if v = f j then 0 else v - k * j

/-- **The graphs of the families**: `N` blocks with `k` new nodes each; block `j` hangs at an arbitrary earlier node `f j`.  It is complete
if `T j = false`, and complete bipartite (places of different parity are linked) if `T j = true`. -/
def branchGraph (N k : ℕ) (f : ℕ → ℕ) (T : ℕ → Bool) : SimpleGraph (Fin (k * N + 1)) where
  Adj a b := a ≠ b ∧ ∃ j < N, BranchIn k f j a ∧ BranchIn k f j b ∧ (T j = true → branchPos k f j a % 2 ≠ branchPos k f j b % 2)
  symm := ⟨fun _ _ h => ⟨h.1.symm, by
    obtain ⟨-, j, h1, h2, h3, h4⟩ := h
    exact ⟨j, h1, h3, h2, fun h => (h4 h).symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The new nodes of block `j`. -/
theorem branch_div {k v j : ℕ} (hk : 1 ≤ k) (hv : 1 ≤ v) : (v - 1) / k = j ↔ k * j < v ∧ v ≤ k * j + k := by
  constructor
  · rintro rfl
    have h1 := Nat.div_add_mod (v - 1) k
    have h2 := Nat.mod_lt (v - 1) hk
    omega
  · rintro ⟨h1, h2⟩
    refine Nat.div_eq_of_lt_le ?_ ?_
    · rw [mul_comm]; omega
    · rw [Nat.succ_mul, mul_comm]; omega

/-- Block `j` fits. -/
theorem branch_room {k N j : ℕ} (hj : j < N) : k * j + k ≤ k * N := by
  rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left k hj

/-- Every node is joined to node `0`. -/
theorem branchGraph_connected (N k : ℕ) (f : ℕ → ℕ) (T : ℕ → Bool) (hk : 1 ≤ k) (hf : ∀ j, f j ≤ k * j) :
    (branchGraph N k f T).Connected := by
  have key : ∀ (m : ℕ) (v : Fin (k * N + 1)), v.val < m → (branchGraph N k f T).Reachable 0 v := by
    intro m
    induction m with
    | zero => intro v hv; omega
    | succ m ih =>
      intro v hv
      by_cases h0 : v.val = 0
      · rw [show v = 0 from Fin.ext h0]
      obtain ⟨h1, h2⟩ := (branch_div hk (show 1 ≤ v.val by omega)).1 rfl
      generalize (v.val - 1) / k = j at *
      have hjN : j < N := by
        by_contra h
        have := Nat.mul_le_mul_left k (not_lt.1 h)
        have := v.isLt
        omega
      have hr := branch_room (k := k) hjN
      have hfj := hf j
      have e0 : branchPos k f j (f j) = 0 := ite_eq_left rfl
      have ev : branchPos k f j v = v - k * j := ite_eq_right (by omega)
      by_cases hp : (v.val - k * j) % 2 = 1
      · refine (ih ⟨f j, by omega⟩ (by simp only; omega)).trans (SimpleGraph.Adj.reachable ⟨fun h => ?_, j, hjN, Or.inl rfl, Or.inr ⟨h1, h2⟩, fun _ => ?_⟩)
        · have := congrArg Fin.val h; simp only at this; omega
        · simp only [e0, ev]; omega
      · have e1 : branchPos k f j (k * j + 1) = 1 := by unfold branchPos; rw [ite_eq_right (by omega)]; omega
        refine (ih ⟨k * j + 1, by omega⟩ (by simp only; omega)).trans (SimpleGraph.Adj.reachable
          ⟨fun h => ?_, j, hjN, Or.inr ⟨by simp only; omega, by simp only; omega⟩, Or.inr ⟨h1, h2⟩, fun _ => ?_⟩)
        · have := congrArg Fin.val h; simp only at this; omega
        · simp only [e1, ev]; omega
  have : Nonempty (Fin (k * N + 1)) := ⟨0⟩
  exact ⟨fun a b => (key _ a (Nat.lt_succ_self _)).symm.trans (key _ b (Nat.lt_succ_self _))⟩

/-- **The instances of the families**: one interval `[1, θ]` on every link, start `0`, any other node as `t`. -/
noncomputable def branchKnown (N k : ℕ) (f : ℕ → ℕ) (T : ℕ → Bool) (hk : 1 ≤ k) (hf : ∀ j, f j ≤ k * j) (t : Fin (k * N + 1))
    (ht : 0 ≠ t) (θ : ℝ) (hθ : 1 ≤ θ) : Known where
  n := k * N + 1
  G := branchGraph N k f T
  connected := branchGraph_connected N k f T hk hf
  lo := fun _ => 1
  hi := fun _ => θ
  lo_pos := fun _ _ => one_pos
  lo_le_hi := fun _ _ => hθ
  s := 0
  t := t
  s_ne_t := ht

/-- The layout of the families. -/
def branchFamily (N k : ℕ) (f : ℕ → ℕ) (hk : 1 ≤ k) (hf : ∀ j, f j ≤ k * j) : BranchLayout (k * N + 1) where
  par v := if v.val = 0 then ⟨N, by have := Nat.mul_le_mul_right N hk; omega⟩
    else ⟨(v.val - 1) / k, by have := Nat.div_le_self (v.val - 1) k; have := v.isLt; omega⟩
  gate j := if h : j.val < N then ⟨f j.val, by have := branch_room (k := k) h; have := hf j.val; omega⟩ else 0
  dep v := v

section Family

variable {N k : ℕ} {f : ℕ → ℕ} {T : ℕ → Bool} (hk : 1 ≤ k) (hf : ∀ j, f j ≤ k * j)

include hk hf

/-- The blocks of the layout are the blocks of the graph. -/
theorem branchFamily_block {j : Fin (k * N + 1)} (hj : j.val < N) (v : Fin (k * N + 1)) :
    v ∈ (branchFamily N k f hk hf).block j ↔ BranchIn k f j v := by
  rw [BranchLayout.mem_block]
  have hg : (branchFamily N k f hk hf).gate j = ⟨f j.val, by have := branch_room (k := k) hj; have := hf j.val; omega⟩ := dite_eq_left hj
  have e2 : v = (branchFamily N k f hk hf).gate j ↔ v.val = f j := by rw [hg, Fin.ext_iff]
  have e1 : (branchFamily N k f hk hf).par v = j ↔ (k * j.val < v.val ∧ v.val ≤ k * j.val + k) := by
    by_cases h0 : v.val = 0
    · have : (branchFamily N k f hk hf).par v = ⟨N, by have := Nat.mul_le_mul_right N hk; omega⟩ := ite_eq_left h0
      rw [this, Fin.ext_iff]
      simp only
      omega
    · have : (branchFamily N k f hk hf).par v = ⟨(v.val - 1) / k, by have := Nat.div_le_self (v.val - 1) k; have := v.isLt; omega⟩ :=
        ite_eq_right h0
      rw [this, Fin.ext_iff, ← branch_div hk (by omega)]
  rw [e1, e2]
  unfold BranchIn
  tauto

/-- The other block numbers have only the node `0`. -/
theorem branchFamily_rest {j : Fin (k * N + 1)} (hj : ¬ j.val < N) {v : Fin (k * N + 1)}
    (hv : v ∈ (branchFamily N k f hk hf).block j) : v = 0 := by
  rcases BranchLayout.mem_block.1 hv with h | h
  · by_contra h0
    have h0' : v.val ≠ 0 := fun h => h0 (Fin.ext h)
    have : (branchFamily N k f hk hf).par v = ⟨(v.val - 1) / k, by have := Nat.div_le_self (v.val - 1) k; have := v.isLt; omega⟩ :=
      ite_eq_right h0'
    rw [this, Fin.ext_iff] at h
    have h1 := ((branch_div hk (by omega)).1 h).1
    have h2 := Nat.mul_le_mul_left k (not_lt.1 hj)
    have := v.isLt
    omega
  · rw [h]; exact dite_eq_right hj

/-- The block number of node `0`. -/
theorem branchFamily_root : ((branchFamily N k f hk hf).par 0).val = N := by
  simp [branchFamily]

/-- The entry of a block comes before its new nodes. -/
theorem branchFamily_near {v : Fin (k * N + 1)} (hv : v ≠ 0) :
    (branchFamily N k f hk hf).gate ((branchFamily N k f hk hf).par v) < v := by
  have hj : ((branchFamily N k f hk hf).par v).val < N := by
    by_contra h
    exact hv (branchFamily_rest hk hf h ((branchFamily N k f hk hf).par_mem v))
  have h0 : v.val ≠ 0 := fun h => hv (Fin.ext h)
  have e : ((branchFamily N k f hk hf).gate ((branchFamily N k f hk hf).par v)).val = f ((branchFamily N k f hk hf).par v).val :=
    congrArg Fin.val (dite_eq_left hj)
  have e' : ((branchFamily N k f hk hf).par v).val = (v.val - 1) / k := congrArg Fin.val (ite_eq_right h0)
  rw [Fin.lt_def, e, e']
  exact (hf _).trans_lt ((branch_div hk (show 1 ≤ v.val by omega)).1 rfl).1

/-- The families are trees of blocks. -/
theorem branchFamily_tree (t : Fin (k * N + 1)) (ht : 0 ≠ t) (θ : ℝ) (hθ : 1 ≤ θ) :
    BranchTree (branchKnown N k f T hk hf t ht θ hθ) (branchFamily N k f hk hf) := by
  have hs := branchFamily_root (N := N) hk hf
  refine ⟨fun v hv => ?_, ?_, fun v hv => ?_, fun a b hab => ?_⟩
  · exact branchFamily_rest hk hf (j := (branchFamily N k f hk hf).par 0) (by rw [hs]; omega) (BranchLayout.mem_block.2 (Or.inl hv))
  · show (branchFamily N k f hk hf).gate ((branchFamily N k f hk hf).par 0) = 0
    exact dite_eq_right (by rw [hs]; omega)
  · exact branchFamily_near hk hf hv
  · obtain ⟨-, j, hj, h1, h2, -⟩ := hab
    have hjn : j < k * N + 1 := by have := Nat.mul_le_mul_right N hk; omega
    exact ⟨⟨j, hjn⟩, (branchFamily_block hk hf (j := ⟨j, hjn⟩) hj a).2 h1, (branchFamily_block hk hf (j := ⟨j, hjn⟩) hj b).2 h2⟩

/-- The blocks of the families are complete or complete bipartite with equal sides. -/
theorem branchFamily_kind (hT : ∀ j, T j = true → k % 2 = 1) (t : Fin (k * N + 1)) (ht : 0 ≠ t) (θ : ℝ) (hθ : 1 ≤ θ)
    (j : Fin (k * N + 1)) : BranchKind (branchGraph N k f T) ((branchFamily N k f hk hf).block j) := by
  by_cases hj : j.val < N
  swap
  · exact Or.inl fun a ha b hb hab => absurd ((branchFamily_rest hk hf hj ha).trans (branchFamily_rest hk hf hj hb).symm) hab
  have hmem := branchFamily_block hk hf hj
  cases hTj : T j.val
  · refine Or.inl fun a ha b hb hab => ⟨hab, j, hj, (hmem a).1 ha, (hmem b).1 hb, fun h => ?_⟩
    rw [hTj] at h; exact absurd h (by simp)
  · have hodd := hT _ hTj
    have hr := branch_room (k := k) hj
    have hfj := hf j.val
    have hjn := j.isLt
    refine Or.inr ⟨fun v => decide (branchPos k f j v % 2 = 1), fun a ha b hb => ⟨fun hab => ?_, fun hab => ?_⟩, ?_⟩
    · obtain ⟨hne, i, hi, h1, h2, h3⟩ := hab
      have hin : i < k * N + 1 := by have := Nat.mul_le_mul_right N hk; omega
      have hij : (⟨i, hin⟩ : Fin (k * N + 1)) = j := (branchFamily_tree (T := T) hk hf t ht θ hθ).unique hne
        ((branchFamily_block hk hf (j := ⟨i, hin⟩) hi a).2 h1) ((branchFamily_block hk hf (j := ⟨i, hin⟩) hi b).2 h2) ha hb
      have hij' : i = j.val := congrArg Fin.val hij
      subst hij'
      have := h3 hTj
      intro h
      rw [decide_eq_decide] at h
      omega
    · refine ⟨fun h => hab (by rw [h]), j, hj, (hmem a).1 ha, (hmem b).1 hb, fun _ h => hab (by simp only [h])⟩
    · have p0 : branchPos k f j (f j) = 0 := ite_eq_left rfl
      have p1 : ∀ u, k * j.val < u → branchPos k f j u = u - k * j := fun u hu => ite_eq_right (by omega)
      have q1 : ∀ v : Fin (k * N + 1), v ∈ ((branchFamily N k f hk hf).block j).filter
          (fun v : Fin (k * N + 1) => decide (branchPos k f j v % 2 = 1) = true) ↔ k * j.val < v.val ∧ v.val ≤ k * j.val + k ∧ (v.val - k * j.val) % 2 = 1 := by
        intro v
        rw [Finset.mem_filter, hmem, decide_eq_true_eq]
        constructor
        · rintro ⟨h | h, h'⟩
          · rw [h, p0] at h'; omega
          · rw [p1 _ h.1] at h'; exact ⟨h.1, h.2, h'⟩
        · rintro ⟨h, h', h''⟩
          exact ⟨Or.inr ⟨h, h'⟩, by rw [p1 _ h]; exact h''⟩
      have q2 : ∀ v : Fin (k * N + 1), v ∈ ((branchFamily N k f hk hf).block j).filter
          (fun v : Fin (k * N + 1) => decide (branchPos k f j v % 2 = 1) = false) ↔
            v.val = f j ∨ (k * j.val < v.val ∧ v.val ≤ k * j.val + k ∧ (v.val - k * j.val) % 2 = 0) := by
        intro v
        rw [Finset.mem_filter, hmem, decide_eq_false_iff_not]
        constructor
        · rintro ⟨h | h, h'⟩
          · exact Or.inl h
          · rw [p1 _ h.1] at h'; exact Or.inr ⟨h.1, h.2, by omega⟩
        · rintro (h | ⟨h, h', h''⟩)
          · exact ⟨Or.inl h, by rw [h, p0]; omega⟩
          · exact ⟨Or.inr ⟨h, h'⟩, by rw [p1 _ h]; omega⟩
      refine Finset.card_nbij' (fun v => ⟨if v.val = k * j.val + 1 then f j else v.val - 1, by split_ifs <;> omega⟩)
        (fun v => ⟨if v.val = f j then k * j.val + 1 else min (v.val + 1) (k * N), by split_ifs <;> omega⟩) ?_ ?_ ?_ ?_
      · intro v hv
        have hv := (q1 v).1 hv
        refine (q2 _).2 ?_
        simp only
        split_ifs <;> omega
      · intro v hv
        have hv := (q2 v).1 hv
        refine (q1 _).2 ?_
        simp only
        split_ifs <;> omega
      · intro v hv
        have hv := (q1 v).1 hv
        apply Fin.ext
        simp only
        split_ifs <;> omega
      · intro v hv
        have hv := (q2 v).1 hv
        apply Fin.ext
        simp only
        split_ifs <;> omega

omit hk hf in
/-- `ϑ = θ` in the families. -/
theorem branchKnown_vartheta (hk : 1 ≤ k) (hf : ∀ j, f j ≤ k * j) (t : Fin (k * N + 1)) (ht : 0 ≠ t) (θ : ℝ) (hθ : 1 ≤ θ) :
    (branchKnown N k f T hk hf t ht θ hθ).vartheta = θ := by
  have : Nonempty (branchKnown N k f T hk hf t ht θ hθ).G.edgeSet := by
    obtain ⟨p⟩ := (branchKnown N k f T hk hf t ht θ hθ).connected.preconnected
      (branchKnown N k f T hk hf t ht θ hθ).s (branchKnown N k f T hk hf t ht θ hθ).t
    cases p with
    | nil => exact absurd rfl ht
    | cons h _ => exact ⟨⟨_, (SimpleGraph.mem_edgeSet _).2 h⟩⟩
  have hc : ∀ e : (branchKnown N k f T hk hf t ht θ hθ).G.edgeSet,
      (branchKnown N k f T hk hf t ht θ hθ).hi e / (branchKnown N k f T hk hf t ht θ hθ).lo e = θ := fun e => div_one θ
  simp only [Known.vartheta, hc, ciSup_const]

end Family

/-- **Below `min(θ, 2)` on both families**, for `1 < θ < 15/7`: any number of blocks of any size, complete and complete bipartite
blocks mixed, each hung at any earlier node, and any `t`. -/
theorem branchesRule_families {θ : ℝ} (h1 : 1 < θ) (h2 : θ < 15 / 7) :
    (1 + 7 * θ) / 8 < min θ 2 ∧ ∀ (N k : ℕ) (f : ℕ → ℕ) (T : ℕ → Bool) (hk : 1 ≤ k) (hf : ∀ j, f j ≤ k * j)
      (_ : ∀ j, T j = true → k % 2 = 1) (t : Fin (k * N + 1)) (ht : 0 ≠ t) (I : Instance),
      I.known = branchKnown N k f T hk hf t ht θ h1.le →
        I.known.vartheta = θ ∧ Solves branchesRule I ∧ ratio branchesRule I ≤ (1 + 7 * θ) / 8 := by
  refine ⟨lt_min (by linarith) (by linarith), fun N k f T hk hf hT t ht I hI => ?_⟩
  obtain ⟨K, w, hw⟩ := I
  obtain rfl : K = _ := hI
  have hv := branchKnown_vartheta (T := T) hk hf t ht θ h1.le
  refine ⟨hv, branchesRule_solves _, ?_⟩
  have := (branchesRule_uniform (I := ⟨_, w, hw⟩) (branchFamily_tree (T := T) hk hf t ht θ h1.le)
    (branchFamily_kind (T := T) hk hf hT t ht θ h1.le) (ℓ := 1) (fun e _ => ⟨rfl, by rw [mul_one]; exact hv.symm⟩)
    (by rw [show (Instance.known ⟨_, w, hw⟩).vartheta = θ from hv]; exact h1)
    (by rw [show (Instance.known ⟨_, w, hw⟩).vartheta = θ from hv]; exact h2)).1
  rwa [show (Instance.known ⟨_, w, hw⟩).vartheta = θ from hv] at this

end MobilityMatters.Survey.OnlineExploration.RowsEstimatesBranches
