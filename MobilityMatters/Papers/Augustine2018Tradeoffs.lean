module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Dispersion of Mobile Robots: a Study of Memory-Time Trade-offs (Augustine and Moses Jr., 2018)

John Augustine and William K. Moses Jr., *Dispersion of Mobile Robots: A Study of Memory-Time
Trade-offs*, arXiv:1707.05629v4 [cs.DC] (full version of the ICDCN 2018 paper), 18 pages.
The PDF is `papers/Augustine2018Tradeoffs.pdf`.

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**
* **Nodes are not anonymous** in the Lean model: `LocalView.nbr : ℕ → Fin n` shows the robot
  the global identities of the neighbours of its node (WRONG MODEL for §2.1).
* **Algorithm 1 is not the paper's**: `prtMove` uses `(st.portEntered + 1) % v.deg`, but
  `portEntered` is only ever the previous *exit* port and `v.entry` is never read; the paper's
  line 3 sets it to the port entered through.  The round counter and the stop after `2n`
  rounds are also missing.  `prt_settles_only_if` and `prt_settled_stays(_run)` are true, but
  about this rule, not the paper's.
* An earlier version of this docstring said that `theorem3_path` and `theorem3_ring` are
  proved here and that the remaining algorithms are given as state machines; neither is in the
  file.

This file formalises the paper's **model** (paper §2.1, with the error above), a **counting
reading** of its memory lower bound (Theorem 2, p. 6), the **counting step** of its time lower
bound (Theorem 1, p. 5), and a rule meant to be Algorithm 1 (`Path-Ring-Tree-LogN`).  No
theorem of the paper is proved unconditionally; see the table.

The paper's remaining algorithms (`Rooted-Graph-LogN`, `Graph-LogN`, `Rooted-Tree-LogN`,
`Graph-N-LogN`) are **not** formalised.

## The model

The paper's model (paper §2.1, "Model"); the Lean model departs from it where the audit
note above says:

* the graph has `n` nodes, `m` edges, maximum degree `Δ` and diameter `D`; the edges are
  unweighted and undirected; the **nodes are anonymous** ("Nodes are anonymous, i.e. they
  don't have unique ID's");
* every node `v` has `deg v` **ports**, numbered `0, …, deg v - 1`, one per incident edge;
  the two ends of an edge carry *unrelated* port numbers ("We do not assume any relation
  between the two port numbers for a given edge"); `PortGraph`;
* the system is **synchronous**: a round has two steps, first the robots co-located on a
  node **communicate** and compute locally, then they **move** along the edge they have
  chosen; "Any number of robots are allowed to move along an edge in a given round";
* every robot has a **unique label** taken from `[1, c log n]`; a robot has no visibility of
  the graph and can only communicate with the robots on its own node; when it moves from `u`
  to `v` it knows the port it left `u` by and the port it entered `v` by; the robots know
  `n` and `m` but neither `D` nor `Δ`;
* the two measures are the **rounds** until dispersion and the **memory** of a robot, that
  is the number of bits it uses (`memBits`).

The *view* of a robot (`view`) is the local information it has in a round: the degree of its
node, the neighbour of each of its ports, the port it entered by, its own label, and the
multiset of the `(label, state)` of the **other** robots at its node -- that is, what the
co-located robots tell it in the communication step.

The **state** of a robot is its persistent memory (`Q`); the memory of an algorithm is
`memBits Q = ⌊log₂ |Q|⌋` bits.

## The proof, in outline

1. **The model** (paper §2.1): `PortGraph`, `LocalView`, `Rule`, `Algo`, `Cfg`, `stepRule`,
   `runRule`, `Dispersed`, `memBits`.
2. **The sticky-robots argument** (`theorem2_sticky`): with `k` **anonymous** robots that all
   start on the same node, two of them have the same state (pigeonhole,
   `exists_two_same_state`), two robots in the same state at the same node with the same
   label take the same action (`step_eq_of_twins`) and therefore stay together for ever
   (`run_twins`), so the configuration is never dispersed (`theorem2_sticky`).
3. **A counting reading of Theorem 2** (`theorem2_counting`): when the label of a robot is
   part of its state and the labels are distinct, the `k` robots have `k` distinct states, so
   the state type has at least `k` elements and a robot needs `⌈log₂ k⌉` bits
   (`theorem2_bits`).  This is a pigeonhole fact (no algorithm; the bound is in `k`, not `n`).
4. `theorem2_sticky_fails_with_distinct_labels`: a two-robot run of a rule that reads labels
   kept outside the state (`Q = Unit`).  It is a fact about this model, not a refutation of
   the paper (see below).
5. **Theorem 1 (p. 5)**: the **dumbbell graph** (`dumbbellRel`), the number of edges of a
   clique (`cliqueEdges`, `two_mul_cliqueEdges`), the counting of the traversals
   (`traversals_le`), and the counting step (`theorem1`), conditional on its key step `hall`.
6. **Algorithm 1**: `PRTState`, `prtRule` (with the error above), `SettlesNow`,
   `prt_settles_only_if`, `prt_settled_stays`, `prt_settled_stays_run`, and `prt_disperses`
   (a tautology; see the table).

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §2.1, the model: the graph, the ports, the anonymity of the nodes | `PortGraph`, `Node` | DEFINED (WRONG MODEL: `LocalView.nbr` reveals the neighbours' global identities) |
| §2.1, the model: the synchronous round, the communication, the move | `Action`, `LocalView`, `view`, `stepRule`, `runRule` | DEFINED |
| §2.1, the model: the label of a robot, the ports it knows | `Agent`, `Agent.label`, `Agent.entry` | DEFINED |
| §2.1, the measures: the rounds, the bits of memory | `memBits` | DEFINED |
| §2.2, the goal: exactly one robot on each node | `Dispersed` | DEFINED |
| Theorem 2, p. 6: the pigeonhole step | `exists_two_same_state` | PROVED (auxiliary) |
| Theorem 2, p. 6: two robots in the same state move in lockstep | `step_eq_of_twins`, `view_eq_of_twins` | PROVED (auxiliary, anonymous-model step) |
| Theorem 2, p. 6: they stay together for ever | `run_twins` | PROVED (auxiliary) |
| Theorem 2, p. 6: hence dispersion is impossible (anonymous robots) | `theorem2_sticky` | PROVED (auxiliary: the anonymous-model step of the paper's argument) |
| Theorem 2, p. 6: the counting reading (the label is part of the state) | `theorem2_counting`, `theorem2_bits` | PROVED (CONDITIONAL: `LabelInState`). A pigeonhole fact `k ≤ |Q|`, not Theorem 2 itself (no algorithm, bound in `k`) |
| **Theorem 2, p. 6: `Ω(log n)` bits, in a faithful model** (anonymous port-labelled graph, synchronous rounds, local communication, the label stored in the state, all robots started on one node) | `DispersionModel.theorem2`, `theorem2_bits`, `theorem2_impossible`, `theorem2_solves` (file `Papers/DispersionModel.lean`); non-vacuity `theorem2_tight` | PROVED (in `DispersionModel.lean`; the bound `⌈log₂ k⌉ ≤ M` for `k ≤ n` robots, the paper's `k = n` included; attained by the walker algorithm on the path) |
| — | `theorem2_sticky_fails_with_distinct_labels` | PROVED, but NOT a result about the paper: it comes from the shape of the model (labels kept outside `Q = Unit`, while `memBits` counts the label in memory) |
| Theorem 1, p. 5: the dumbbell graph | `dumbbellRel`, `dumbbellRel_sym`, `dumbbellRel_irrefl` | DEFINED, with the two auxiliary lemmas PROVED |
| Theorem 1, p. 5: the number of edges of a clique | `cliqueEdges`, `two_mul_cliqueEdges` | PROVED (auxiliary) |
| Theorem 1, p. 5: at most `n` edges are traversed per round | `traversals_le` | PROVED (auxiliary) |
| §3.1, p. 5: `Ω(D)` rounds (all robots on one node, a node at distance `D`) | `DispersionModel.omegaD`, `dist_le_of_dispersed_all`; non-vacuity `dist_path_end` | PROVED (in `DispersionModel.lean`; the bound proved is `T ≥ D`, stronger than the paper's `D − 1`) |
| Theorem 1, p. 5: `Ω(n)` rounds in the worst case | `theorem1` | PROVED (CONDITIONAL: `hall : cliqueEdges s ≤ traversalsIn sched T`, which is the key step; the theorem never uses `dumbbellRel` or an algorithm) |
| Algorithm 1, p. 6: `Path-Ring-Tree-LogN` | `PRTState`, `prtRule`, `prtAlgo`, `SettlesNow` | DEFINED (WRONG ALGORITHM: the entry port is never read; no round counter or stop) |
| Algorithm 1, p. 6: a robot settles only when the settling condition holds | `prt_settles_only_if` | PROVED, about the Lean rule (not the paper's) |
| Algorithm 1, p. 6: a settled robot stays put for ever | `prt_settled_stays`, `prt_settled_stays_run` | PROVED, about the Lean rule (not the paper's) |
| Theorem 3, p. 6: dispersion in `O(n)` rounds | `prt_disperses` | STATED ONLY. NOT PROVED: the Lean theorem is a tautology (`hsettled` and `hexcl` give the conclusion directly; `hsettled` needs the sweep argument, not an induction), and there is no `O(n)` bound |
| Theorem 3, p. 6: the walk of a robot visits every node in `2n` rounds | — | STATED ONLY (the sweep lemma is not formalised) |
| Theorem 4, p. 7: `Rooted-Graph-LogN` in `O(m)` rounds | — | STATED ONLY (the algorithm is not formalised) |
| Theorem 5, p. 9: `Graph-LogN` in `O(mn)` rounds | — | STATED ONLY (the algorithm is not formalised) |
| Theorem 6, p. 12 and Lemma 1, p. 13: `Rooted-Tree-LogN` in `O(D²)` rounds | — | STATED ONLY (the algorithm is not formalised) |
| Theorem 7, p. 15: `Graph-N-LogN` in `O(m)` rounds with `O(n log n)` bits | — | STATED ONLY (the algorithm is not formalised) |

Genuinely proved paper statements: Theorem 2 and the `Ω(D)` bound of §3.1, both in the faithful
model of `Papers/DispersionModel.lean` (not in this file's model, whose errors are listed
above).  Honest CONDITIONAL in this file: Theorem 1 (on `hall`) and the counting reading of
Theorem 2 (on `LabelInState`).

## Gaps and errors found in the paper

* **Withdrawn after the audit (22 Oct 2026).**  An earlier version of this section claimed
  that Theorem 2 is "refuted" because the sticky argument fails for labelled robots
  (`theorem2_sticky_fails_with_distinct_labels`).  That claim is withdrawn: the Lean
  counterexample comes from the shape of the model (labels kept outside the state `Q = Unit`),
  not from the paper.
* **Withdrawn after the audit (22 Oct 2026).**  An earlier version claimed that "Theorem 3 is
  not proved for trees" because the rule is a rotor walk.  That claim is withdrawn: the rule
  "leave through (entry port + 1) mod degree" makes an Euler tour of any tree, whatever the
  port labelling.
* **Theorem 1 (p. 5) rests on an adversary claim that the paper only asserts.**  The last
  sentence of the proof -- "There exists a dumbbell graph for every deterministic algorithm
  that guarantees that the first bridge is explored in either the last round or the second to
  last round" -- is the essential step (the port labelling of the dumbbell is chosen by the
  adversary).  `theorem1` takes it as the hypothesis `hall`.
* **Theorem 7 (p. 15) and the class of graphs.**  The theorem says "on rooted graphs", while
  the section (§5) is titled "Dispersion with `O(n log n)` Bits of Memory" and §5.1
  "Dispersion on a Graph"; the initialisation of Algorithm 8 presupposes that all the robots
  start on the same node, so the statement of the theorem is the right one.
-/

namespace MobilityMatters.Papers.Augustine2018Tradeoffs

open Classical

/-! ## The model (paper §2.1) -/

variable {n k : ℕ}

/-- The nodes of the graph: `n` of them.  The nodes are **anonymous** (paper §2.1: "Nodes
are anonymous, i.e. they don't have unique ID's"). -/
abbrev Node (n : ℕ) := Fin n

/-- A **port-labelled graph** (paper §2.1, "Parameters of graph"): an undirected graph on `n`
anonymous nodes, in which every node `v` has `deg v` **ports**, numbered `0, …, deg v - 1`, one
per incident edge; the port `p` of `v` leads to the node `nbr v p`, which carries the port
`nbrPort v p`.

The paper: "For each node, a unique integer in `[0, δ − 1]`, where `δ` is the degree of the
node, called port number is assigned to each edge connected to that node.  Edges can be thought
of as bridges between two nodes, where each node has its own port to denote the bridge.  We do
not assume any relation between the two port numbers for a given edge." -/
structure PortGraph (n : ℕ) where
  /-- The degree of a node: the number of its ports. -/
  deg : Fin n → ℕ
  /-- The node the port `p` of `v` leads to. -/
  nbr : Fin n → ℕ → Fin n
  /-- The port of the neighbour through which the edge is entered. -/
  nbrPort : Fin n → ℕ → ℕ
  /-- The port at the far end of the edge is a port of that node. -/
  hdeg : ∀ v p, p < deg v → nbrPort v p < deg (nbr v p)
  /-- The edge is symmetric: the far end of the edge leads back to `v`. -/
  hsym : ∀ v p, p < deg v → nbr (nbr v p) (nbrPort v p) = v
  /-- ... and through the very port one came in by. -/
  hsymPort : ∀ v p, p < deg v → nbrPort (nbr v p) (nbrPort v p) = p
  /-- Two different ports of a node lead to two different neighbours: the graph is simple. -/
  hinj : ∀ v p q, p < deg v → q < deg v → p ≠ q → nbr v p ≠ nbr v q

/-- What a robot does in a round (paper §2.1, "Type of communication": the round has two
steps, first the robot computes, then "if the robot has decided to move along a given edge, it
will then move along it"): it stays on its node, or it leaves through the port `p`. -/
inductive Action where
  | stay
  | leave (p : ℕ)
  deriving DecidableEq, Repr

/-- The **local view** of a robot in a round: what it knows without looking at the graph.

* `deg` is the degree of its node, `nbr p` the neighbour of its port `p` (the robot sees the
  ports of its own node);
* `entry` is the port through which it entered its node (`none` before the first move);
* `label` is its own label;
* `others` is the multiset of the `(label, state)` of the **other** robots at its node: this is
  what the co-located robots tell it in the communication step of the round. -/
structure LocalView (n : ℕ) (Q : Type) where
  /-- The degree of the node of the robot. -/
  deg : ℕ
  /-- The neighbour of each port of the node. -/
  nbr : ℕ → Fin n
  /-- The port through which the robot entered its node. -/
  entry : Option ℕ
  /-- The label of the robot. -/
  label : ℕ
  /-- The `(label, state)` of the other robots at the node. -/
  others : Multiset (ℕ × Q)

/-- The transition rule of an algorithm: from its own state and its local view, a robot
computes its next state and its action (paper §2.1: "perform local computations"). -/
abbrev Rule (n : ℕ) (Q : Type) := Q → LocalView n Q → Q × Action

/-- An algorithm: the initial state of a robot and its transition rule. -/
structure Algo (n : ℕ) (Q : Type) where
  /-- The initial state of a robot. -/
  initState : Q
  /-- The transition rule. -/
  rule : Rule n Q

/-- The local information of a robot: its **state** (its persistent memory), the port through
which it entered its node, and its **label** (paper §2.1: "Each robot has a unique label taken
from the range `[1, c log n]`"). -/
structure Agent (Q : Type) where
  /-- The internal state of the robot: its persistent memory. -/
  state : Q
  /-- The port through which the robot entered its current node; `none` before the first
  move. -/
  entry : Option ℕ
  /-- The label of the robot. -/
  label : ℕ

/-- A **configuration** of the robots: the node of each robot and its local information.
Several robots may share a node. -/
abbrev Cfg (n k : ℕ) (Q : Type) := Fin k → Fin n × Agent Q

/-- The **view** of the robot `i` in the configuration `cfg`: the local information it has in
the round (paper §2.1, "Type of communication": the first step of a round lets the robots
co-located on a node communicate and compute locally).

The `others` component is the multiset of the `(label, state)` of the robots at the node of `i`,
*minus one occurrence* of the pair of `i` itself: the robot cannot tell itself apart from the
other robots, so it removes one occurrence of its own `(label, state)`. -/
def view (G : PortGraph n) {Q : Type} [DecidableEq Q] (cfg : Cfg n k Q) (i : Fin k) :
    LocalView n Q :=
  let all : Multiset (ℕ × Q) :=
    ((Finset.univ.filter fun j => (cfg j).1 = (cfg i).1).val.map
      fun j => ((cfg j).2.label, (cfg j).2.state))
  { deg := G.deg (cfg i).1
    nbr := G.nbr (cfg i).1
    entry := (cfg i).2.entry
    label := (cfg i).2.label
    others := all.erase ((cfg i).2.label, (cfg i).2.state) }

/-- One round, for the robot `i`: it computes its next state and its action from its state and
its view, and then it moves (paper §2.1). -/
def step (G : PortGraph n) {Q : Type} [DecidableEq Q] (A : Algo n Q)
    (cfg : Cfg n k Q) (i : Fin k) : Fin n × Agent Q :=
  let ag := (cfg i).2
  let v := view G cfg i
  let out := A.rule ag.state v
  match out.2 with
  | .stay => ((cfg i).1, ⟨out.1, ag.entry, ag.label⟩)
  | .leave p => (G.nbr (cfg i).1 p, ⟨out.1, some (G.nbrPort (cfg i).1 p), ag.label⟩)

/-- The run of the robots, in synchronous rounds. -/
def run (G : PortGraph n) {Q : Type} [DecidableEq Q] (A : Algo n Q)
    (cfg0 : Cfg n k Q) : ℕ → Cfg n k Q
  | 0 => cfg0
  | t + 1 => fun i => step G A (run G A cfg0 t) i

/-- The configuration is **dispersed** when the robots stand on pairwise distinct nodes
(paper §2.2: "we arrive at a configuration where exactly one robot is present on each node"). -/
def Dispersed {n k : ℕ} {Q : Type} (cfg : Cfg n k Q) : Prop :=
  Function.Injective fun i => (cfg i).1

/-- The **memory** of a robot, in bits (paper §2.1, "Complexity measures"): the number of bits
its state needs.  The paper counts the label in the memory of the robot (the label is
`Θ(log n)` bits). -/
def memBits (Q : Type) [Fintype Q] : ℕ := Nat.log2 (Fintype.card Q)

/-- **A state type of `s` bits holds `2^s` values.**  This is the statement that links the
number of bits to the number of states (paper §2.1). -/
def HasAtMost (s : ℕ) (Q : Type) [Fintype Q] : Prop := Fintype.card Q ≤ 2 ^ s

/-! ## Theorem 2 (p. 6): the memory lower bound

The paper's Theorem 2: "Assuming all robots are given the same amount of memory, robots require
`Ω(log n)` bits of memory each for any deterministic algorithm to achieve dispersion on a
graph."

The proof is the "sticky robots" argument: if the robots have `o(log n)` bits, two of them have
the same state; being co-located and running the same deterministic algorithm, they make the
same moves for ever, and so they never stand on two different nodes.

The argument is carried out below in two readings, because the paper mixes them.

### The sticky-robots reading: anonymous robots -/

/-- **The pigeonhole step (paper, p. 6).**  If the state type has fewer than `k` elements, two
of the `k` robots have the same state. -/
lemma exists_two_same_state {Q : Type} [Fintype Q] (hcard : Fintype.card Q < k)
    (cfg : Cfg n k Q) : ∃ i j : Fin k, i ≠ j ∧ (cfg i).2.state = (cfg j).2.state :=
  Fintype.exists_ne_map_eq_of_card_lt (fun i => (cfg i).2.state) (by simpa using hcard)

/-- **The views of two twins are equal.**  Two robots on the same node, with the same state,
the same label and the same entry port, see the same thing: the same ports, the same entry
port, the same label, and the same multiset of the `(label, state)` of the other robots at the
node. -/
lemma view_eq_of_twins (G : PortGraph n) {Q : Type} [DecidableEq Q] (cfg : Cfg n k Q)
    {i j : Fin k}
    (hnode : (cfg i).1 = (cfg j).1) (hstate : (cfg i).2.state = (cfg j).2.state)
    (hlabel : (cfg i).2.label = (cfg j).2.label)
    (hentry : (cfg i).2.entry = (cfg j).2.entry) : view G cfg i = view G cfg j := by
  have hset : (Finset.univ.filter fun x : Fin k => (cfg x).1 = (cfg i).1)
      = Finset.univ.filter fun x : Fin k => (cfg x).1 = (cfg j).1 := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hx
      rw [hnode] at hx
      exact hx
    · intro hx
      rw [← hnode] at hx
      exact hx
  have hall : ((Finset.univ.filter fun x : Fin k => (cfg x).1 = (cfg i).1).val.map
        fun x => ((cfg x).2.label, (cfg x).2.state))
      = ((Finset.univ.filter fun x : Fin k => (cfg x).1 = (cfg j).1).val.map
        fun x => ((cfg x).2.label, (cfg x).2.state)) := by rw [hset]
  have herase : ((cfg i).2.label, (cfg i).2.state) = ((cfg j).2.label, (cfg j).2.state) :=
    Prod.ext hlabel hstate
  have hdeg : G.deg (cfg i).1 = G.deg (cfg j).1 := by rw [hnode]
  have hnbr : G.nbr (cfg i).1 = G.nbr (cfg j).1 := by rw [hnode]
  unfold view
  dsimp only
  rw [hdeg, hnbr, hall, herase]
  simp only [hentry, hlabel]

/-- **Two twins move in lockstep (paper, p. 6: "they will perform the same moves").**  Two
robots on the same node, with the same state, the same label and the same entry port, take the
same action and get the same new state; in particular they stay on the same node. -/
lemma step_eq_of_twins (G : PortGraph n) {Q : Type} [DecidableEq Q] (A : Algo n Q)
    (cfg : Cfg n k Q) {i j : Fin k} (hnode : (cfg i).1 = (cfg j).1)
    (hstate : (cfg i).2.state = (cfg j).2.state)
    (hlabel : (cfg i).2.label = (cfg j).2.label)
    (hentry : (cfg i).2.entry = (cfg j).2.entry) :
    step G A cfg i = step G A cfg j := by
  have hv : view G cfg i = view G cfg j := view_eq_of_twins G cfg hnode hstate hlabel hentry
  unfold step
  dsimp only
  rw [hv]
  simp only [hnode, hstate, hlabel, hentry]

/-- **The twins stay together for ever (paper, p. 6: "they can be considered 'sticky'
robots").** -/
lemma run_twins (G : PortGraph n) {Q : Type} [DecidableEq Q] (A : Algo n Q) (cfg0 : Cfg n k Q)
    {i j : Fin k} (hnode : (cfg0 i).1 = (cfg0 j).1)
    (hstate : (cfg0 i).2.state = (cfg0 j).2.state)
    (hlabel : (cfg0 i).2.label = (cfg0 j).2.label)
    (hentry : (cfg0 i).2.entry = (cfg0 j).2.entry) :
    ∀ t : ℕ,
      (run G A cfg0 t i).1 = (run G A cfg0 t j).1 ∧
      (run G A cfg0 t i).2.state = (run G A cfg0 t j).2.state ∧
      (run G A cfg0 t i).2.label = (run G A cfg0 t j).2.label ∧
      (run G A cfg0 t i).2.entry = (run G A cfg0 t j).2.entry := by
  intro t
  induction t with
  | zero =>
    exact ⟨hnode, hstate, hlabel, hentry⟩
  | succ t ih =>
    obtain ⟨hn, hs, hl, he⟩ := ih
    have hstep := step_eq_of_twins G A (run G A cfg0 t) hn hs hl he
    have h1 : run G A cfg0 (t + 1) i = step G A (run G A cfg0 t) i := rfl
    have h2 : run G A cfg0 (t + 1) j = step G A (run G A cfg0 t) j := rfl
    rw [h1, h2, hstep]
    exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Theorem 2 of the paper, in the sticky-robots reading (p. 6).**

`k` **anonymous** robots -- all with the same label -- start on the same node of a graph with
`k` nodes.  If the state type of the algorithm has fewer than `k` elements, then **no**
execution of **any** deterministic algorithm disperses them: two of the robots have the same
state, they are co-located, and they therefore move in lockstep for ever (paper, p. 6). -/
theorem theorem2_sticky (G : PortGraph n) {Q : Type} [Fintype Q] [DecidableEq Q] (A : Algo n Q)
    (hcard : Fintype.card Q < k) (cfg0 : Cfg n k Q)
    (hroot : ∃ v, ∀ i, (cfg0 i).1 = v)
    (hlabel : ∃ l, ∀ i, (cfg0 i).2.label = l)
    (hentry : ∀ i, (cfg0 i).2.entry = none) :
    ∀ t : ℕ, ¬ Dispersed (run G A cfg0 t) := by
  obtain ⟨i, j, hij, hstate⟩ := exists_two_same_state hcard cfg0
  obtain ⟨v, hv⟩ := hroot
  obtain ⟨l, hl⟩ := hlabel
  intro t
  obtain ⟨hn, _, _, _⟩ := run_twins G A cfg0 (i := i) (j := j) ((hv i).trans (hv j).symm) hstate
    ((hl i).trans (hl j).symm) ((hentry i).trans (hentry j).symm) t
  intro hdis
  exact hij (hdis hn)

/-! ### The counting reading: the label is part of the memory -/

/-- The **label of a robot is part of its state**: the state of a robot determines its label.
This is the paper's accounting (paper §2.1: the label is one of the `c log n` bits the robot
carries). -/
def LabelInState {Q : Type} (cfg : Cfg n k Q) (lab : Q → ℕ) : Prop :=
  ∀ i, (cfg i).2.label = lab (cfg i).2.state

/-- **Theorem 2 of the paper, in the counting reading (p. 6).**  When the label of a robot is
part of its state and the labels are pairwise distinct, the `k` robots have `k` pairwise
distinct states; hence the state type has at least `k` elements, and a robot needs
`⌈log₂ k⌉` bits of memory.

This is the form of Theorem 2 that holds in the paper's own model, in which the robots carry
**unique labels** (paper §2.1). -/
theorem theorem2_counting {Q : Type} [Fintype Q] (cfg : Cfg n k Q) (lab : Q → ℕ)
    (hin : LabelInState cfg lab)
    (huniq : Function.Injective fun i => (cfg i).2.label) : k ≤ Fintype.card Q := by
  have hinj : Function.Injective fun i => (cfg i).2.state := by
    intro i j hij
    have e1 : (cfg i).2.state = (cfg j).2.state := hij
    have h1 := hin i
    have h2 := hin j
    rw [e1] at h1
    exact huniq (h1.trans h2.symm)
  simpa using Fintype.card_le_of_injective _ hinj

/-- **The bits.**  If a robot's state is one of `2^s` values and the `k` robots have pairwise
distinct labels which are part of their state, then `s ≥ ⌊log₂ k⌋`: the memory of a robot is
`Ω(log k)` bits (paper, p. 6). -/
theorem theorem2_bits {Q : Type} [Fintype Q] (cfg : Cfg n k Q) (lab : Q → ℕ)
    (hin : LabelInState cfg lab)
    (huniq : Function.Injective fun i => (cfg i).2.label) (s : ℕ)
    (hmem : Fintype.card Q ≤ 2 ^ s) : Nat.log2 k ≤ s := by
  by_cases hk0 : k = 0
  · rw [hk0, Nat.log2_zero]
    omega
  have hk := theorem2_counting cfg lab hin huniq
  have hk2 : k ≤ 2 ^ s := le_trans hk hmem
  have hk3 : k < 2 ^ (s + 1) := by
    have h2 : 2 ^ s < 2 ^ (s + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self s)
    omega
  rw [Nat.log2_eq_log_two]
  have hlog : Nat.log 2 k < s + 1 :=
    (Nat.log_lt_iff_lt_pow (b := 2) (x := s + 1) (y := k) (by norm_num) (by omega)).2 hk3
  omega

/-! ### The gap in the paper's Theorem 2: distinct labels break the sticky argument -/

/-- **A tiny graph**: two nodes, one edge, one port at each node. -/
def twoNodeGraph : PortGraph 2 where
  deg := fun _ => 1
  nbr := fun v _ => if v.val = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
  nbrPort := fun _ _ => 0
  hdeg := by
    intro v p hp
    show (0 : ℕ) < 1
    omega
  hsym := by
    intro v p hp
    apply Fin.ext
    by_cases h : v.val = 0
    · simp [h]
    · have h1 : v.val = 1 := by omega
      simp [h1]
  hsymPort := by
    intro v p hp
    show (0 : ℕ) = p
    have h1 : p < 1 := hp
    omega
  hinj := by
    intro v p q hp' hq' hne
    have h1 : p < 1 := hp'
    have h2 : q < 1 := hq'
    omega

/-- **The "lowest label settles" rule**: a robot settles (stays for ever) when it is the
lowest-labelled robot at its node, and otherwise it leaves through the port `0`.  This is the
rule the paper's algorithms use (paper, p. 6, line 4 of Algorithm 1). -/
def lowestLabelRule : Rule 2 Unit := fun _ v =>
  if ∀ p ∈ v.others, v.label ≤ p.1 then ((), .stay) else ((), .leave 0)

/-- **The counterexample to the sticky argument with distinct labels.**  Two robots on the
same node, with different labels, do **not** move in lockstep: the lower-labelled one settles
and the other one leaves.  **Audit (22 Oct 2026):** this is a fact about the Lean model (the
labels are kept outside the state `Q = Unit`), not a refutation of the paper's Theorem 2; the
earlier "error in the paper" claim built on it is withdrawn. -/
theorem theorem2_sticky_fails_with_distinct_labels :
    let G := twoNodeGraph
    let A : Algo 2 Unit := ⟨(), lowestLabelRule⟩
    let cfg0 : Cfg 2 2 Unit := fun i => (⟨0, by decide⟩, ⟨(), none, i.val⟩)
    (run G A cfg0 1 0).1 ≠ (run G A cfg0 1 1).1 := by
  dsimp
  decide

/-! ## Theorem 1 (p. 5): the `Ω(n)` rounds lower bound

The paper's Theorem 1: "Any deterministic dispersion algorithm to solve dispersion on arbitrary
graphs requires `Ω(n)` rounds in the worst case."

The proof builds a **dumbbell graph** (p. 5): two cliques of `⌊n/2⌋` nodes joined by two
**bridges**.  The model is then *altered in favour of the algorithm*: "We assume that nodes
have unique identities.  We assume that a central authority can coordinate all the robots and
tell them where to move each round."  The counting is then: "Since there are `n` robots, the
controller can explore at most `n` new edges each round.  There are a total of at least
`⌊n/2⌋ * (⌊n/2⌋ − 1)/2` edges to explore, two of which act as bridges.  Thus it takes
`Ω(⌊n/2⌋ * (⌊n/2⌋ − 1)/2)/n) = Ω(n)` rounds to explore all edges."

The last step of the paper's proof -- the choice of the port labelling, which delays the
discovery of the bridges -- is asserted and not proved; it is the hypothesis `hall` below. -/

/-- The **dumbbell graph** of the paper (p. 5), on `2s` nodes: the cliques
`A = {0, …, s-1}` and `B = {s, …, 2s-1}` are complete graphs with the edge `(0, s-1)` of `A`
and the edge `(s, 2s-1)` of `B` removed, and the two **bridges** `(0, s)` and `(s-1, 2s-1)`
added.

Each disjunct is symmetric in `x` and `y`, which is what the paper needs: "The dumbbell graph
is similar to an n-barbell graph but requires two bridges from a clique and ensures that every
node within a clique has the same degree." -/
def dumbbellRel (s : ℕ) (x y : Fin (2 * s)) : Prop :=
  (x.val < s ∧ y.val < s ∧ x.val ≠ y.val
      ∧ ¬ (x.val + y.val = s - 1 ∧ (x.val = 0 ∨ y.val = 0)))
  ∨ (s ≤ x.val ∧ s ≤ y.val ∧ x.val ≠ y.val
      ∧ ¬ (x.val + y.val = 3 * s - 1 ∧ (x.val = s ∨ y.val = s)))
  ∨ (x.val + y.val = s ∧ (x.val = 0 ∨ y.val = 0))
  ∨ (x.val + y.val = 3 * s - 2 ∧ (x.val = s - 1 ∨ y.val = s - 1))

/-- The relation of the dumbbell graph is **symmetric** (the graph is undirected). -/
lemma dumbbellRel_sym (s : ℕ) {x y : Fin (2 * s)} (h : dumbbellRel s x y) : dumbbellRel s y x := by
  rcases h with h1 | h2 | h3 | h4
  · refine Or.inl ⟨h1.2.1, h1.1, Ne.symm h1.2.2.1, ?_⟩
    rintro ⟨hA, hB | hB⟩
    · exact h1.2.2.2 ⟨by omega, Or.inr hB⟩
    · exact h1.2.2.2 ⟨by omega, Or.inl hB⟩
  · refine Or.inr (Or.inl ⟨h2.2.1, h2.1, Ne.symm h2.2.2.1, ?_⟩)
    rintro ⟨hA, hB | hB⟩
    · exact h2.2.2.2 ⟨by omega, Or.inr hB⟩
    · exact h2.2.2.2 ⟨by omega, Or.inl hB⟩
  · refine Or.inr (Or.inr (Or.inl ⟨by omega, ?_⟩))
    cases h3.2 with
    | inl hB => exact Or.inr hB
    | inr hB => exact Or.inl hB
  · refine Or.inr (Or.inr (Or.inr ⟨by omega, ?_⟩))
    cases h4.2 with
    | inl hB => exact Or.inr hB
    | inr hB => exact Or.inl hB

/-- The relation of the dumbbell graph is **irreflexive**: the graph has no loop (the cliques
are complete graphs, and the removed edges and the bridges join two distinct nodes). -/
lemma dumbbellRel_irrefl (s : ℕ) (hs : 1 ≤ s) {x : Fin (2 * s)} : ¬ dumbbellRel s x x := by
  intro h
  rcases h with h1 | h2 | h3 | h4
  · exact h1.2.2.1 rfl
  · exact h2.2.2.1 rfl
  · have hB' : x.val = 0 := h3.2.elim id id
    have hA : x.val + x.val = s := h3.1
    simp only [hB'] at hA
    omega
  · have hB' : x.val = s - 1 := h4.2.elim id id
    have hle : 2 ≤ 3 * s := by omega
    have hsub := Nat.sub_add_cancel hle
    have hB'' : x.val + 1 = s := by rw [hB', Nat.sub_add_cancel hs]
    omega

/-- The **number of edges of a clique** on `s` nodes: the number of pairs `i < j`, that is
`∑ i < s, i = s * (s - 1) / 2`.  The paper (p. 5) writes this as
`⌊n/2⌋ * (⌊n/2⌋ − 1)/2`. -/
def cliqueEdges (s : ℕ) : ℕ := ∑ i ∈ Finset.range s, i

/-- **The counting of the clique (paper, p. 5).**  `2 * cliqueEdges s = s * (s - 1)`: a clique
on `s` nodes has `s * (s - 1) / 2` edges. -/
lemma two_mul_cliqueEdges (s : ℕ) : 2 * cliqueEdges s = s * (s - 1) := by
  unfold cliqueEdges
  rw [Nat.mul_comm, Finset.sum_range_id_mul_two]

/-- A **schedule of traversals** in the model of the paper's Theorem 1: in the round `t`, the
robot `i` traverses the edge `sched t i`, if any.  This is what the "central authority" of the
paper's proof prescribes. -/
def Schedule (n : ℕ) : Type := ℕ → Fin n → Option (Sym2 (Fin n))

/-- The **number of edge traversals** of the schedule in the first `T` rounds. -/
def traversalsIn {n : ℕ} (sched : Schedule n) (T : ℕ) : ℕ :=
  ∑ t ∈ Finset.range T, ∑ i : Fin n, (if (sched t i).isSome then 1 else 0)

/-- **The counting of the paper (p. 5): "Since there are `n` robots, the controller can explore
at most `n` new edges each round."**  In `T` rounds, the `n` robots traverse at most `n * T`
edges. -/
lemma traversals_le {n : ℕ} (sched : Schedule n) (T : ℕ) : traversalsIn sched T ≤ n * T := by
  unfold traversalsIn
  calc ∑ t ∈ Finset.range T, ∑ i : Fin n, (if (sched t i).isSome then 1 else 0)
      ≤ ∑ _t ∈ Finset.range T, ∑ _i : Fin n, (1 : ℕ) := by
        refine Finset.sum_le_sum fun t _ => ?_
        refine Finset.sum_le_sum fun i _ => ?_
        split <;> omega
    _ = T * n := by simp [Finset.sum_const, Finset.card_range]
    _ ≤ n * T := by rw [Nat.mul_comm]

/-- **Theorem 1 of the paper (p. 5).**  In the model of the paper ("a central authority can
coordinate all the robots and tell them where to move each round"), let the `2s` robots of the
dumbbell graph traverse the edges of a clique of `s` nodes before any robot crosses one of the
two **bridges** -- this is the adversary's choice of the port labelling, which the paper
asserts ("There exists a dumbbell graph for every deterministic algorithm that guarantees that
the first bridge is explored in either the last round or the second to last round") without
proving.  Then the number of rounds before the first crossing is at least `s/4`: the running
time of dispersion on arbitrary graphs is `Ω(n)` in the worst case.

The hypothesis `hall` is the paper's unproved step; the rest is the paper's counting. -/
theorem theorem1 {s : ℕ} (sched : Schedule (2 * s)) (T : ℕ) (hs : 1 ≤ s)
    (hall : cliqueEdges s ≤ traversalsIn sched T) : s - 1 ≤ 4 * T := by
  have hcount := traversals_le sched T
  have hle : cliqueEdges s ≤ 2 * (s * T) := by
    have h1 := le_trans hall hcount
    rwa [Nat.mul_assoc] at h1
  have hcl : 2 * cliqueEdges s = s * (s - 1) := two_mul_cliqueEdges s
  have hA : s * (s - 1) ≤ 2 * (2 * (s * T)) := by
    have h1 : 2 * cliqueEdges s ≤ 2 * (2 * (s * T)) := Nat.mul_le_mul_left 2 hle
    rwa [hcl] at h1
  have hB : s * (s - 1) ≤ s * (4 * T) := by
    calc s * (s - 1) ≤ 2 * (2 * (s * T)) := hA
      _ = 4 * (s * T) := by omega
      _ = s * (4 * T) := by
        calc 4 * (s * T) = (s * 4) * T := by rw [← Nat.mul_assoc, Nat.mul_comm 4 s]
          _ = s * (4 * T) := by rw [← Nat.mul_assoc]
  have hpos : 0 < s := by omega
  exact Nat.le_of_mul_le_mul_left hB hpos


/-! ## Theorem 3 (p. 6): the algorithm `Path-Ring-Tree-LogN`

The paper's Algorithm 1 (p. 6) is a depth-first search with three variables per robot:
`port entered`, `settled` and `rnd cntr`.  In each round the robot

1. checks whether the node it is on already has a robot assigned to it, and whether it is the
   lowest-labelled robot presently on that node; if both hold, it **assigns itself to the
   node** and sets `settled`;
2. otherwise it leaves through the port `(port entered + 1) mod degree`, and remembers that
   port.

A robot that has settled never moves again. -/

/-- The state of a robot running **Algorithm 1** (`Path-Ring-Tree-LogN`): the paper's three
variables `port entered`, `settled` and `rnd cntr` (paper, p. 6). -/
structure PRTState where
  /-- `port entered`: the port through which the robot entered its current node. -/
  portEntered : ℕ
  /-- `settled`: whether the robot has assigned itself to a node. -/
  settled : Bool
  /-- `rnd cntr`: the round counter; the algorithm runs for `2n` rounds. -/
  rndCtr : ℕ

/-- The **settling condition** of Algorithm 1 (line 4): the node has no robot assigned to it
and the robot is the lowest-labelled robot presently on the node. -/
def SettlesNow {n : ℕ} (v : LocalView n PRTState) : Prop :=
  (∀ p ∈ v.others, p.2.settled = false) ∧ (∀ p ∈ v.others, v.label ≤ p.1)

/-- The state of a robot that moves on: it remembers the port it leaves by (paper, p. 6,
line 7: `port entered ← (port entered + 1) mod degree of node`).  **Audit (22 Oct 2026):** the
paper's line 3 first sets `port entered` to the port the robot entered by (`v.entry`); this rule
never reads `v.entry`, so `portEntered` is the previous *exit* port and the rule is not the
paper's Algorithm 1. -/
def prtMove (st : PRTState) (v : LocalView n PRTState) : PRTState :=
  { st with portEntered := (st.portEntered + 1) % v.deg }

/-- **Algorithm 1** (`Path-Ring-Tree-LogN`), the rule of each robot (paper, p. 6). -/
noncomputable def prtRule (n : ℕ) : Rule n PRTState := fun st v =>
  if SettlesNow v then ({ st with settled := true }, .stay)
  else if st.settled then (st, .stay)
  else let st' := prtMove st v
    (st', .leave st'.portEntered)

/-- **The algorithm `Path-Ring-Tree-LogN`** with its initial state (`port entered ← 0`,
`settled ← FALSE`, `rnd cntr ← 0`; paper, p. 6). -/
noncomputable def prtAlgo (n : ℕ) : Algo n PRTState := ⟨⟨0, false, 0⟩, prtRule n⟩

/-- One round, for the robot `i`, with the transition rule given directly. -/
noncomputable def stepRule (G : PortGraph n) {Q : Type} [DecidableEq Q] (rule : Rule n Q)
    (cfg : Cfg n k Q) (i : Fin k) : Fin n × Agent Q :=
  let ag := (cfg i).2
  let v := view G cfg i
  let out := rule ag.state v
  match out.2 with
  | .stay => ((cfg i).1, ⟨out.1, ag.entry, ag.label⟩)
  | .leave p => (G.nbr (cfg i).1 p, ⟨out.1, some (G.nbrPort (cfg i).1 p), ag.label⟩)

/-- The run of the agents with the transition rule given directly. -/
noncomputable def runRule (G : PortGraph n) {Q : Type} [DecidableEq Q] (rule : Rule n Q)
    (cfg0 : Cfg n k Q) : ℕ → Cfg n k Q
  | 0 => cfg0
  | t + 1 => fun i => stepRule G rule (runRule G rule cfg0 t) i

/-- The state of a robot after a round is the state the rule computed. -/
lemma stepRule_state (G : PortGraph n) (cfg : Cfg n k PRTState) (i : Fin k) :
    (stepRule G (prtRule n) cfg i).2.state = (prtRule n (cfg i).2.state (view G cfg i)).1 := by
  unfold stepRule
  dsimp only
  cases h : (prtRule n (cfg i).2.state (view G cfg i)).2 <;> rfl

/-- **Step 1 of the algorithm: a robot that settles does so only when the settling condition
holds.**  If the robot `i` settles in a round in which it was not settled yet, then it is the
lowest-labelled robot at its node and no robot at that node is settled. -/
lemma prt_rule_settles_only_if (st : PRTState) {n : ℕ} (v : LocalView n PRTState)
    (hns : st.settled = false) (hs : (prtRule n st v).1.settled = true) : SettlesNow v := by
  by_cases h : SettlesNow v
  · exact h
  · rw [prtRule, if_neg h] at hs
    by_cases h2 : st.settled = true
    · rw [if_pos h2] at hs
      have h' : (true : Bool) = false := h2 ▸ hns
      simp at h'
    · rw [if_neg h2] at hs
      simp only [prtMove] at hs
      have h' : (true : Bool) = false := hs ▸ hns
      simp at h'

/-- **Step 1 of the algorithm, for a run.** -/
lemma prt_settles_only_if (G : PortGraph n) (cfg : Cfg n k PRTState) (i : Fin k)
    (hns : (cfg i).2.state.settled = false)
    (hs : (stepRule G (prtRule n) cfg i).2.state.settled = true) :
    SettlesNow (view G cfg i) := by
  rw [stepRule_state] at hs
  exact prt_rule_settles_only_if (cfg i).2.state (view G cfg i) hns hs

/-- **Step 2 of the algorithm: a settled robot stays settled, and stays on its node.** -/
lemma prt_settled_stays (G : PortGraph n) (cfg : Cfg n k PRTState) (i : Fin k)
    (hs : (cfg i).2.state.settled = true) :
    (stepRule G (prtRule n) cfg i).1 = (cfg i).1 ∧
      (stepRule G (prtRule n) cfg i).2.state.settled = true := by
  unfold stepRule prtRule
  dsimp only
  by_cases h : SettlesNow (view G cfg i)
  · rw [if_pos h]
    exact ⟨rfl, by simp⟩
  · rw [if_neg h, if_pos hs]
    exact ⟨rfl, hs⟩

/-- **The settled robots stay put for ever.** -/
lemma prt_settled_stays_run (G : PortGraph n) (cfg0 : Cfg n k PRTState) (i : Fin k)
    (t : ℕ) (hs : (runRule G (prtRule n) cfg0 t i).2.state.settled = true) :
    ∀ t' ≥ t, (runRule G (prtRule n) cfg0 t' i).1 = (runRule G (prtRule n) cfg0 t i).1 ∧
      (runRule G (prtRule n) cfg0 t' i).2.state.settled = true := by
  refine Nat.le_induction ?_ ?_
  · exact ⟨rfl, hs⟩
  · intro m hm ih
    have hstep := prt_settled_stays G (runRule G (prtRule n) cfg0 m) i ih.2
    have hrec : runRule G (prtRule n) cfg0 (m + 1) i
        = stepRule G (prtRule n) (runRule G (prtRule n) cfg0 m) i := rfl
    rw [hrec, hstep.1, hstep.2]
    exact ⟨ih.1, rfl⟩

/-- **Theorem 3 of the paper (p. 6), in the shape of the paper's proof.**  The robots run
`Path-Ring-Tree-LogN`; by the end of the round `T` every robot is settled (this is the
paper's argument: the robot with the smallest label visits every node within `2n` rounds,
and it either settles or finds every node already assigned) and at most one robot is settled
at a node (the paper's argument: "no more than one robot will be assigned to any given node
because robot labels are unique").  Then the configuration at the round `T` is dispersed.

**Audit (22 Oct 2026): this is a tautology, not Theorem 3.**  The two hypotheses `hsettled`
(everyone is settled) and `hexcl` (settled robots are on distinct nodes) give the conclusion
directly.  `hsettled` does not follow from the rule-level lemmas by an induction: it needs the
sweep argument, which is not formalised, and the rule `prtRule` is not the paper's (it never
reads the entry port).  There is no `O(n)` bound. -/
theorem prt_disperses {n k : ℕ} (G : PortGraph n) (cfg0 : Cfg n k PRTState) (T : ℕ)
    (hsettled : ∀ i : Fin k, (runRule G (prtRule n) cfg0 T i).2.state.settled = true)
    (hexcl : ∀ v : Fin n, ∀ i j : Fin k, i ≠ j →
      (runRule G (prtRule n) cfg0 T i).1 = v → (runRule G (prtRule n) cfg0 T j).1 = v →
      (runRule G (prtRule n) cfg0 T i).2.state.settled = true →
      (runRule G (prtRule n) cfg0 T j).2.state.settled = false) :
    Dispersed (runRule G (prtRule n) cfg0 T) := by
  intro i j hij
  by_contra hne
  have hnot := hexcl (runRule G (prtRule n) cfg0 T i).1 i j hne rfl hij.symm (hsettled i)
  have h' : (true : Bool) = false := hsettled j ▸ hnot
  simp at h'

end MobilityMatters.Papers.Augustine2018Tradeoffs
