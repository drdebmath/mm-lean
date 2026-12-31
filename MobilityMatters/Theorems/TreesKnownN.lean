module

public import MobilityMatters.Theorems.ExplorationKnownN
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic

@[expose] public section

set_option linter.style.haveILetI false

/-!
# Tree exploration with stop when the size is known: the model and the counting argument

This file is a work in progress on the report `proof/trees-known-n.md` (*Tree exploration
with stop when `n` is known*).  The report's Theorem 4 is

> **Theorem 4 (stop, nothing known or a known upper bound).** Every robot with `K` states
> fails to explore with stop some tree of maximum degree 3 with at most
> `N_K = 6K·2^{16K} + K²(16K + 3^K) + 4 ≤ 2^{20K}` nodes.

and its Theorem 5 is

> **Theorem 5 (stop, `n` known exactly).** Let `A_n` be a robot with `K(n)` states that
> explores with stop every `n`-node tree of maximum degree 3.  (a) Fix `K` … the set of
> sizes `n ≥ n_0(K) = 3·2^{16K}` for which a `K`-state robot works is contained in one
> interval `[m, (2K+1)m)`.  In particular, for each `K` only finitely many `n` have
> `K(n) ≤ K`, so `K(n) → ∞`.

**Theorem 4 is *not* proved in this file.**  What is proved here is the model of the
report, the words of the Cayley graph `Γ = Z₂ * Z₂ * Z₂` in which the coloured trees
live, the *autonomy* of the robot on the internal nodes, and the *pigeonhole over the
states* (Lemma 2 of the report).  These are the two ingredients on which the report's
Lemma 3 (the unfolding) and Theorem 4 rest; the unfolding itself, which needs the
geometry of the axis of a hyperbolic element of `Γ` and a global consistency argument
about the unfolded tree, is out of reach here and is not formalised.  See the table at the
end of this file.

## Linkage to the survey (artifact audit, hub task 332)

* **Class**: a supporting lemma file (with partial work on a project report); it proves no
  generated row.  **User**: `Theorems/TreesEveryN.lean` (`orbit_case` is `lemma2`).  That user,
  and its own user `Theorems/TreesEveryNPumping.lean`, are not reachable from the root and
  prove no row (class (d), see the Linkage section of `TreesEveryN.lean`), so through them
  this file supports nothing that reaches the survey.
* **Survey records**: none is proved here.  The survey's row on trees with stop,
  `obligation_lb_Diks2004Tree_trees_stop_0` (`Ω(log log log n)` bits, [Diks2004Tree]
  Thm 3.2), is proved independently by `DiksLower` (`verify/survey/exploration.md`, row 18);
  the report's Theorems 4 and 5 (`Ω(log log n)` bits; `n` known exactly) are project results
  (`verify/survey/NEW-RESULTS.md`), not survey records, and are not formalised.
* **Reachable**: imported by the root `MobilityMatters.lean`.

## The model

The model is the model of [Diks2004Tree] as described in Section 1 of the report.

* **Trees and ports.**  Trees are finite, unlabelled and undirected; at a node of degree
  `d` the ports are `0, …, d - 1` and the two port numbers of the ends of an edge are
  chosen independently.  A *coloured* tree (Section 4.1 of the report) is a tree of
  maximum degree three in which every edge whose two ends are internal carries the same
  colour at both ends; the ports of an internal node are the colours of its three
  incident edges.  Coloured trees are modelled here as subtrees of the Cayley graph
  `Γ = Z₂ * Z₂ * Z₂` of the free product of three copies of the group of order two,
  whose nodes are the *reduced words* over the three colours (`Word`, `Reduced`).
* **Robot.**  A robot with `K` states is a deterministic Moore machine: an initial state,
  an output map `lambda` (the state determines the exit port), a transition map `delta`
  reading the input (entry port, degree of the node entered), and a set of halting states.
  On a node of degree `d` the robot uses the port `lambda s % d` (Section 1 of the
  report).  The state machine is the `MooreAgent` of the sibling file
  `MobilityMatters.Theorems.ExplorationKnownN`; only the *run* differs, because the
  report's convention lets the robot always move, while the sibling file's convention
  lets a robot get stuck at a node with too few ports.
* **Goal.**  *Exploration with stop*: from every start node the run reaches a halting
  state and every node of the tree is visited at or before the halting time
  (`ColouredTree.ExploresWithStop`); the robot *fails* on a tree when it does not
  (`ColouredTree.FailsOn`).
* **Memory.**  `ceil (log2 K)` bits, where `K` is the number of states.

## The proof, in outline

1. **The words of `Γ`.**  A word over the three colours is *reduced* if it has no two
   adjacent equal letters; the reduced words are the nodes of `Γ`.  The reduction `red`
   cancels adjacent equal letters, and the product in `Γ` is the reduced form of the
   concatenation (`redAux`, `red`, `redAux_append`).
2. **The directions.**  `gammaNeighbour w p` is the neighbour of `w` in the direction of
   the colour `p`; it is reduced, and it is an involution
   (`gammaNeighbour_reduced`, `gammaNeighbour_involutive`).  These are the elementary
   facts of the free product that the report's geometry rests on.
3. **The model.**  `ColouredTree` is a finite tree of maximum degree three with a port
   numbering, in which the ports of the internal nodes are the colours of the incident
   edges (`internal_direction`) and the two ends of an internal edge carry the same
   colour (`internal_colour`).  `ColouredTree.run` is the run of the robot on such a
   tree, and `ColouredTree.ExploresWithStop` is the goal.
4. **The autonomy of the robot on the internal nodes** (Section 4.2 of the report):
   `step_internal` — while the robot only meets internal nodes, its behaviour is
   described by the single function `internalNext A s = A.delta s (A.lambda s % 3) 3`,
   independently of the tree.  The state sequence of the robot in the internal region is
   `internalStates`, i.e. the iteration of `internalNext` (`internalStates_eq_iterate`),
   and `run_internal` says that the *whole* run inside the internal region is described
   by that sequence.
5. **Lemma 2 of the report (the pigeonhole over the states)**: `lemma2` — the sequence
   `σ, F σ, F² σ, …` of the states either meets a halting state among its first `K`
   terms, or is eventually periodic with a period `p` and a preperiod `t` with
   `t + p ≤ K`.  This is the counting step of the report: an autonomous walk on `K`
   states is described by `K` states only.

## What is not proved here

* The report's **Lemma 0** (the family of `H`-deep trees of every size) and the
  concrete tree `T_0`, the ball of radius `16K` in `Γ`, are not formalised.
* The report's **Lemma 2 (escape)** — the dichotomy between a bounded walk and a walk
  escaping along the axis of a hyperbolic element of `Γ` — is not formalised: it needs
  the cyclically reduced form of a word and the metric of `Γ`.
* The report's **Lemma 3 (the unfolding)** and hence **Theorem 4** and **Theorem 5** are
  not formalised.  The unfolding needs the global consistency of the unfolded tree
  (the report's (★)), which in turn needs the Fine–Wilf lemma on periodic words.

## Correspondence

| human proof (report `proof/trees-known-n.md`) | Lean declaration | status |
|---|---|---|
| §1, the model: trees, ports, the Moore machine, exploration with stop | `ColouredTree`, `MooreAgent` (of `ExplorationKnownN`), `ColouredTree.run`, `ColouredTree.ExploresWithStop`, `ColouredTree.FailsOn` | proved |
| §4.1, the Cayley graph `Γ = Z₂ * Z₂ * Z₂` and the reduced words | `Word`, `Reduced`, `push`, `redAux`, `red`, `redAux_append`, `red_reduced` | proved |
| §4.1, the directions of the edges of a coloured tree | `gammaNeighbour`, `gammaNeighbour_reduced`, `gammaNeighbour_involutive`, `lastOf`, `lastOf_append` | proved |
| §4.2, the robot is autonomous on the internal nodes | `internalNext`, `internalStates`, `internalStates_eq_iterate`, `step_internal`, `run_internal` | proved |
| §4.2, Lemma 2, the pigeonhole over the states (cases (H) and (B)) | `lemma2` | proved |
| §4.1, Lemma 0: deep trees of every size `n ≥ 3·2^H - 2` | — | not formalised |
| §4.4, the tree `T_0`, the ball of radius `16K` in `Γ`, of size `3·2^{16K} - 2` | — | not formalised |
| §4.2, Lemma 2 (escape): the dichotomy "bounded" / "escaping" and the axis | — | not formalised |
| §4.3, Lemma 3: the unfolding | — | not formalised |
| §4.4, Theorem 4: every `K`-state robot fails on a tree of at most `2^{20K}` nodes | — | not formalised |
| §4.4, Theorem 5: `K(n) → ∞` for `n` known exactly | — | not formalised |

-/

namespace MobilityMatters.Theorems.TreesKnownN

open MobilityMatters.Theorems.ExplorationKnownN

/-! ## The model -/

/-- A **colour** of an edge of a coloured tree: `0`, `1` or `2`.  In the report's model
(Section 4.1) the three ports of an internal node (a node of degree three) are the colours
of its three incident edges, and the two ends of an internal edge carry the same colour. -/
abbrev Colour := Fin 3

/-- A **word** over the colours.  The nodes of the Cayley graph `Γ = Z₂ * Z₂ * Z₂` are
the reduced words: the colour word of the path from the root to the node. -/
abbrev Word := List Colour

/-- A word is **reduced** if it has no two adjacent equal letters. -/
def Reduced (w : Word) : Prop := w.IsChain (fun a b => a ≠ b)

/-- The last letter of a word, if it has one. -/
def lastOf : Word → Option Colour
  | [] => none
  | [c] => some c
  | _c :: d :: cs => lastOf (d :: cs)

/-- The last letter of a word is its `getLast?`. -/
theorem lastOf_eq_getLast? (w : Word) : lastOf w = w.getLast? := by
  induction w with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons d ds =>
      simp only [lastOf, List.getLast?_cons_cons]
      exact ih

/-- **Push** a colour onto a word: the colour cancels the last colour of the word when
the two are equal.  This is the reduction of the concatenation `w ++ [c]`. -/
def push : Colour → Word → Word
  | c, [] => [c]
  | c, w => if lastOf w = some c then w.dropLast else w ++ [c]

/-- The reduction of a word computed with a stack: `redAux w acc` reduces `w` onto the
stack `acc`. -/
def redAux : Word → Word → Word
  | [], acc => acc
  | c :: cs, acc => redAux cs (push c acc)

/-- The **reduced form** of a word: the word obtained by cancelling adjacent equal
letters.  The nodes of `Γ = Z₂ * Z₂ * Z₂` are the reduced words, and the product in
`Γ` is the reduced form of the concatenation. -/
def red : Word → Word := fun w => redAux w []

/-! ### Basic facts about words -/

/-- Reducing a concatenation: `redAux (a ++ b) acc = redAux b (redAux a acc)`.  This is
the congruence property of the reduction used everywhere below. -/
theorem redAux_append (a b acc : Word) : redAux (a ++ b) acc = redAux b (redAux a acc) := by
  induction a generalizing acc with
  | nil => rfl
  | cons c a ih => simp only [List.cons_append, redAux, ih]

/-- A reduced word without its last letter is reduced. -/
theorem Reduced.dropLast {w : Word} (h : Reduced w) : Reduced w.dropLast :=
  List.IsChain.dropLast h

/-- The first `n` letters of a reduced word are reduced. -/
theorem Reduced.take {w : Word} (h : Reduced w) (n : ℕ) : Reduced (w.take n) :=
  List.IsChain.take h n

/-- A reduced word followed by a colour different from its last colour is reduced. -/
theorem Reduced.append_singleton {w : Word} (h : Reduced w) {c : Colour}
    (hc : w.getLast? ≠ some c) : Reduced (w ++ [c]) := by
  apply h.append (List.IsChain.singleton c)
  intro x hx y hy
  have hy' : some c = some y := by simpa using hy
  have hy'' : y = c := Option.some.inj hy'.symm
  rw [hy'']
  have hx' : w.getLast? = some x := Option.mem_def.mp hx
  intro h
  exact hc (by rw [hx', h])

/-- Pushing a colour onto a reduced word gives a reduced word. -/
theorem push_reduced {c : Colour} {acc : Word} (hacc : Reduced acc) : Reduced (push c acc) := by
  unfold Reduced at hacc ⊢
  cases acc with
  | nil => exact List.IsChain.singleton c
  | cons c' cs =>
    have key : push c (c' :: cs) =
        (if lastOf (c' :: cs) = some c then (c' :: cs).dropLast else (c' :: cs) ++ [c]) := by
      simp only [push]
    rw [key]
    split
    · rename_i h
      exact List.IsChain.dropLast hacc
    · rename_i h
      exact Reduced.append_singleton hacc (by simpa [lastOf_eq_getLast?] using h)

/-- The reduction of a word is reduced. -/
theorem redAux_reduced {w acc : Word} (hacc : Reduced acc) : Reduced (redAux w acc) := by
  induction w generalizing acc with
  | nil => exact hacc
  | cons c cs ih => exact ih (push_reduced hacc)

/-- The reduced form of a word is reduced. -/
theorem red_reduced (w : Word) : Reduced (red w) := redAux_reduced (List.IsChain.nil)

/-- **The neighbour of `w` in the direction of the colour `p`** in the 3-regular tree
`Γ = Z₂ * Z₂ * Z₂`: the child `w ++ [p]` when `p` differs from the colour of the edge
to the parent of `w`, and the parent of `w` otherwise.  This is the "direction" of an
edge of the report's coloured trees. -/
def gammaNeighbour (w : Word) (p : Colour) : Word :=
  if lastOf w = some p then w.dropLast else w ++ [p]

/-- The neighbour of a node in a direction is reduced. -/
theorem gammaNeighbour_reduced {w : Word} (hw : Reduced w) (p : Colour) :
    Reduced (gammaNeighbour w p) := by
  by_cases h : lastOf w = some p
  · rw [gammaNeighbour, ite_eq_left h]
    exact hw.dropLast
  · rw [gammaNeighbour, ite_eq_right h]
    exact hw.append_singleton (by simpa [lastOf_eq_getLast?] using h)

/-- The last letter of a nonempty word does not change when a letter is put in front of
it. -/
theorem lastOf_cons {c : Colour} {X : Word} (hX : X ≠ []) : lastOf (c :: X) = lastOf X := by
  cases X with
  | nil => contradiction
  | cons d ds =>
    cases ds with
    | nil => rfl
    | cons e es => rfl

/-- In a reduced word of length at least two, the last letter differs from the
second-to-last one.  This is the fact used below to see that the neighbour operation is
an involution. -/
theorem Reduced.last_two_ne {w : Word} (hw : Reduced w) (hne : 2 ≤ w.length) :
    ∀ (p : Colour), w.getLast? = some p →
    ∀ (q : Colour), w.dropLast.getLast? = some q → p ≠ q := by
  have hne'' : w ≠ [] := by
    cases w with
    | nil => simp at hne
    | cons c cs => simp
  have hne' : w.dropLast ≠ [] := by
    intro hc
    have : w.dropLast.length = 0 := by rw [hc]; simp
    rw [List.length_dropLast] at this
    omega
  have hrel := List.IsChain.rel_getLast_dropLast hw hne'
  have hrel' : w.dropLast.getLast hne' ≠ w.getLast hne'' := by
    intro hh
    apply hrel
    rw [← hh]
  intro p hp q hq
  have h1 : w.getLast? = some (w.getLast hne'') := List.getLast?_eq_some_getLast hne''
  have h2 : w.dropLast.getLast? = some (w.dropLast.getLast hne') :=
    List.getLast?_eq_some_getLast hne'
  have h3 : w.getLast hne'' = p := by rw [h1] at hp; exact Option.some.inj hp
  have h4 : w.dropLast.getLast hne' = q := by rw [h2] at hq; exact Option.some.inj hq
  rw [h3, h4] at hrel'
  exact fun h => hrel' h.symm

/-- The last letter of the concatenation `w ++ [p]` is `p`. -/
theorem lastOf_append (w : Word) (p : Colour) : lastOf (w ++ [p]) = some p := by
  rw [lastOf_eq_getLast?, List.getLast?_concat]

/-- The neighbour operation is an involution on reduced words: going one step in the
direction of the colour `p` and then one step back returns to the starting node. -/
theorem gammaNeighbour_involutive {w : Word} (hw : Reduced w) (p : Colour) :
    gammaNeighbour (gammaNeighbour w p) p = w := by
  by_cases h : lastOf w = some p
  · have hinner : gammaNeighbour w p = w.dropLast := by
      rw [gammaNeighbour, ite_eq_left h]
    rw [hinner]
    have hne : w ≠ [] := by
      intro hc
      rw [hc] at h
      simp [lastOf] at h
    by_cases hlen : 2 ≤ w.length
    · have h2 : lastOf w.dropLast ≠ some p := by
        intro hc
        have hlast : w.getLast? = some p := by rw [← lastOf_eq_getLast?]; exact h
        have hsec : w.dropLast.getLast? = some p := by rw [← lastOf_eq_getLast?]; exact hc
        exact absurd rfl (Reduced.last_two_ne hw hlen p hlast p hsec)
      rw [gammaNeighbour, ite_eq_right h2]
      have hlast : w.getLast hne = p := by
        have h3 : w.getLast? = some (w.getLast hne) := List.getLast?_eq_some_getLast hne
        rw [← lastOf_eq_getLast?] at h3
        rw [h3] at h
        exact Option.some.inj h
      rw [← hlast]
      exact List.dropLast_concat_getLast hne
    · have hw1 : w = [w.getLast hne] := by
        cases w with
        | nil => contradiction
        | cons c cs =>
          cases cs with
          | nil => rfl
          | cons d ds => simp at hlen
      have hcp : w.getLast hne = p := by
        have : lastOf w = some (w.getLast hne) := by
          rw [lastOf_eq_getLast?]
          exact List.getLast?_eq_some_getLast hne
        rw [this] at h
        exact Option.some.inj h
      rw [hw1, hcp]
      simp [gammaNeighbour, lastOf]
  · have hinner : gammaNeighbour w p = w ++ [p] := by
      rw [gammaNeighbour, ite_eq_right h]
    rw [hinner]
    have h2 : lastOf (w ++ [p]) = some p := lastOf_append w p
    rw [gammaNeighbour, ite_eq_left h2]
    simp

/-- The parent of a nonempty word is its last letter removed. -/
theorem gammaNeighbour_parent {w : Word} (_hw : w ≠ []) (p : Colour)
    (hp : lastOf w = some p) : gammaNeighbour w p = w.dropLast := by
  rw [gammaNeighbour, ite_eq_left hp]

/-- The child of `w` in the direction `p` is `w ++ [p]` when `p` is not the colour of
the edge to the parent. -/
theorem gammaNeighbour_child {w : Word} (p : Colour) (hp : lastOf w ≠ some p) :
    gammaNeighbour w p = w ++ [p] := by
  rw [gammaNeighbour, ite_eq_right hp]

/-! ### Coloured trees -/

/-- A **coloured tree** (Section 4.1 of the report): a finite tree of maximum degree
three, modelled as a subtree of the Cayley graph `Γ = Z₂ * Z₂ * Z₂` together with a
numbering of the ports.

* `node` is the set of nodes, a prefix-closed set of reduced words;
* `deg` is the degree of a node;
* `port w p` is the neighbour reached through the port `p` of the node `w`, together with
  the port at that neighbour by which one comes back (the involution property `inv`);
* `internal_direction` says that at an internal node (degree three) the port `p` leads
  to the neighbour in the direction of the colour `p` — this is the report's symmetric
  colouring, where the ports of an internal node are the colours of its three edges;
* `internal_colour` says that the two ends of an internal edge carry the same colour.

The port numbering at the terminals (the nodes of degree one or two) is the adversary's
choice, as in the report. -/
structure ColouredTree where
  /-- the nodes of the tree: a prefix-closed set of reduced words -/
  node : Word → Prop
  /-- the root is a node of the tree -/
  root_mem : node []
  /-- the node set is closed under taking prefixes -/
  prefix_closed : ∀ {w c}, node (w ++ [c]) → node w
  /-- the degree of a node -/
  deg : Word → ℕ
  /-- the port map: the neighbour reached through the port `p` of the node `w`, together
      with the port at that neighbour by which one comes back -/
  port : Word → ℕ → Option (Word × ℕ)
  /-- the ports of the node `w` are exactly `0, …, deg w - 1` -/
  exists_port : ∀ (w : Word) (p : ℕ), node w → ((port w p).isSome ↔ p < deg w)
  /-- the involution property of the port map: the port `q` at the neighbour `w'` leads
      back to `w` -/
  inv : ∀ (w : Word) (p : ℕ) (w' : Word) (q : ℕ), node w → port w p = some (w', q) →
    port w' q = some (w, p)
  /-- at an internal node the port `p` leads to the neighbour in the direction of the
      colour `p` -/
  internal_direction : ∀ {w : Word} {p : ℕ} {w' : Word} {q : ℕ}, deg w = 3 → p < deg w →
    port w p = some (w', q) → ∃ c : Colour, c.val = p ∧ w' = gammaNeighbour w c
  /-- the two ends of an internal edge carry the same colour -/
  internal_colour : ∀ {w : Word} {p : ℕ} {w' : Word} {q : ℕ}, deg w = 3 → deg w' = 3 →
    port w p = some (w', q) → q = p

/-- Build a coloured tree from its data.  The properties of the port map are
discharged here, outside the structure, where the port map is still a transparent
function and can therefore be computed with. -/
def ColouredTree.ofPortMap
    (node : Word → Prop) (hroot : node []) (hprefix : ∀ {w c}, node (w ++ [c]) → node w)
    (deg : Word → ℕ) (port : Word → ℕ → Option (Word × ℕ))
    (hex : ∀ (w : Word) (p : ℕ), node w → ((port w p).isSome ↔ p < deg w))
    (hinv : ∀ (w : Word) (p : ℕ) (w' : Word) (q : ℕ), node w → port w p = some (w', q) →
      port w' q = some (w, p))
    (hdir : ∀ {w : Word} {p : ℕ} {w' : Word} {q : ℕ}, deg w = 3 → p < deg w →
      port w p = some (w', q) → ∃ c : Colour, c.val = p ∧ w' = gammaNeighbour w c)
    (hcol : ∀ {w : Word} {p : ℕ} {w' : Word} {q : ℕ}, deg w = 3 → deg w' = 3 →
      port w p = some (w', q) → q = p) : ColouredTree where
  node := node
  root_mem := hroot
  prefix_closed := hprefix
  deg := deg
  port := port
  exists_port := hex
  inv := hinv
  internal_direction := hdir
  internal_colour := hcol

/-! ### The robot on a coloured tree -/

variable {S : Type}

/-- One step of the robot on the tree `T`.  Following Section 1 of the report, the robot
leaves a node of degree `d` by the port `A.lambda s % d`; it reads the input (entry
port, degree of the node entered) and updates its state.  A robot in a halting state does
not move. -/
def ColouredTree.step (T : ColouredTree) (A : MooreAgent S) (c : Word × S) : Word × S :=
  if A.halt c.2 then c
  else
    match T.port c.1 (A.lambda c.2 % T.deg c.1) with
    | none => c
    | some (w, q) => (w, A.delta c.2 q (T.deg w))

/-- The run of the robot on the tree `T`, started at the node `v₀`. -/
def ColouredTree.run (T : ColouredTree) (A : MooreAgent S) (v₀ : Word) : ℕ → Word × S
  | 0 => (v₀, A.init)
  | t + 1 => T.step A (T.run A v₀ t)

/-- The node the robot occupies at time `t`. -/
def ColouredTree.pos (T : ColouredTree) (A : MooreAgent S) (v₀ : Word) (t : ℕ) : Word :=
  (T.run A v₀ t).1

/-- The state of the robot at time `t`. -/
def ColouredTree.st (T : ColouredTree) (A : MooreAgent S) (v₀ : Word) (t : ℕ) : S :=
  (T.run A v₀ t).2

/-- **Exploration with stop** (Section 1 of the report) on a coloured tree: from every
start node the run reaches a halting state, and every node of the tree is visited at or
before the halting time. -/
def ColouredTree.ExploresWithStop (T : ColouredTree) (A : MooreAgent S) : Prop :=
  ∀ v : Word, T.node v → ∃ h : ℕ, A.halt (T.st A v h) = true ∧
    ∀ w : Word, T.node w → ∃ t ≤ h, T.pos A v t = w

/-- The robot **fails** on the tree `T`: it does not explore `T` with stop. -/
def ColouredTree.FailsOn (T : ColouredTree) (A : MooreAgent S) : Prop :=
  ¬ T.ExploresWithStop A

/-! ### The autonomous behaviour of the robot on the internal nodes -/

/-- **The autonomy of the robot on the internal nodes** (Section 4.2 of the report).  If
the robot stands at an internal node `w` (a node of degree three) in the state `s`, and
the node it enters is internal as well, then it moves to the neighbour `w'` in the
direction of the colour `A.lambda s % 3` and its new state is
`A.delta s (A.lambda s % 3) 3`.

This is the report's key observation: while the robot only meets internal nodes, its
behaviour does not depend on the tree at all, and is described by the single function
`internalNext`.  The hypothesis `hport` records that the exit port of the robot at `w`
leads to `w'`; the report's colouring (`internal_colour`) says that the two ends of an
internal edge carry the same colour, so the entry port is `A.lambda s % 3` as well. -/
theorem step_internal (T : ColouredTree) (A : MooreAgent S) {w w' : Word} {s : S} {q : ℕ}
    (hnh : ¬ A.IsHalt s) (hw : T.deg w = 3)
    (hport : T.port w (A.lambda s % 3) = some (w', q)) (hw' : T.deg w' = 3) :
    T.step A (w, s) = (w', A.delta s (A.lambda s % 3) 3) := by
  have hq : q = A.lambda s % 3 := T.internal_colour hw hw' hport
  have hfalse : A.halt s = false := bool_ne_true_eq_false hnh
  have hdeg : T.deg w = 3 := hw
  simp only [ColouredTree.step, hfalse, hport, hdeg, hq, hw']
  rfl



/-- The **autonomous transition function** of the robot: when the robot stands at an
internal node (a node of degree three) in the state `s`, it leaves by the port
`A.lambda s % 3` and, if the node it enters is internal as well, its new state is
`A.delta s (A.lambda s % 3) 3`.  This does not depend on the tree (Section 4.2 of the
report). -/
def internalNext (A : MooreAgent S) (s : S) : S :=
  A.delta s (A.lambda s % 3) 3

/-- The sequence of states of the robot while it only sees internal nodes: the state
`internalStates A σ t` is the state of the robot after `t` steps in the internal region,
starting from the state `σ`. -/
def internalStates (A : MooreAgent S) (σ : S) : ℕ → S
  | 0 => σ
  | t + 1 => internalNext A (internalStates A σ t)

/-- The `n`-fold iteration of a function `f`. -/
def iterateF (f : S → S) : ℕ → S → S
  | 0, x => x
  | n + 1, x => f (iterateF f n x)

/-- The autonomous state sequence is the iteration of the autonomous transition
function. -/
theorem internalStates_eq_iterate (A : MooreAgent S) (σ : S) (t : ℕ) :
    internalStates A σ t = iterateF (internalNext A) t σ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : internalStates A σ (t + 1) = internalNext A (internalStates A σ t) := rfl
    rw [h, ih]
    rfl

/-- **The run of the robot in the internal region is autonomous** (Section 4.2 of the
report).  Suppose the robot starts at an internal node in the state `σ`, never reaches a
halting state, and only ever stands on internal nodes.  Then after `t` steps its state is
`internalStates A σ t`, the `t`-th iterate of the autonomous transition function: the
whole run inside the internal region is described by `internalNext` alone, and does not
depend on the tree. -/
theorem run_internal (T : ColouredTree) (A : MooreAgent S) {w₀ : Word}
    (hnever : ∀ t : ℕ, ∀ w : Word, ∀ s : S, T.run A w₀ t = (w, s) → ¬ A.IsHalt s)
    (hdeg : ∀ t : ℕ, ∀ w : Word, ∀ s : S, T.run A w₀ t = (w, s) → T.deg w = 3)
    (hnode : ∀ t : ℕ, ∀ w : Word, ∀ s : S, T.run A w₀ t = (w, s) → T.node w) :
    ∀ t : ℕ, ∃ w : Word, T.run A w₀ t = (w, internalStates A A.init t) := by
  intro t
  induction t with
  | zero => exact ⟨w₀, rfl⟩
  | succ t ih =>
    obtain ⟨w, hw⟩ := ih
    have hnot : ¬ A.IsHalt (internalStates A A.init t) := by
      intro hcon
      exact hnever t w _ hw hcon
    have hwdeg : T.deg w = 3 := hdeg t w _ hw
    have hfalse : A.halt (internalStates A A.init t) = false := bool_ne_true_eq_false hnot
    have hport : ∃ w' q, T.port w (A.lambda (internalStates A A.init t) % 3) = some (w', q) := by
      have hsome : (T.port w (A.lambda (internalStates A A.init t) % 3)).isSome :=
        (T.exists_port w (A.lambda (internalStates A A.init t) % 3) (hnode t w _ hw)).mpr
          (by omega)
      cases h : T.port w (A.lambda (internalStates A A.init t) % 3) with
      | none => rw [h] at hsome; simp at hsome
      | some wq => exact ⟨wq.1, wq.2, by rw [Prod.mk.eta]⟩
    obtain ⟨w', q, hport'⟩ := hport
    have hrunsucc : T.run A w₀ (t + 1) =
        (w', A.delta (internalStates A A.init t) q (T.deg w')) := by
      have hrun : T.run A w₀ (t + 1) = T.step A (T.run A w₀ t) := rfl
      rw [hrun, hw]
      simp only [ColouredTree.step]
      rw [hfalse, hwdeg, hport']
      rfl
    have hw'deg : T.deg w' = 3 := hdeg (t + 1) w' _ hrunsucc
    have hq : q = A.lambda (internalStates A A.init t) % 3 :=
      T.internal_colour hwdeg hw'deg hport'
    refine ⟨w', ?_⟩
    rw [hrunsucc, hq, hw'deg]
    rfl


/-- **Lemma 2 of the report (the pigeonhole over the states).**  Let `F` be a function on
a state set of size `K` and `σ` a state.  Then (a disjunction, with no hypothesis on `σ`)
either one of `σ, F σ, …, F^{K-1} σ` is a halting state of `A`, or there are `t` and `p`
with `t + p ≤ K` and `1 ≤ p` such that `F^{t+p} σ = F^t σ`: the sequence of states is
eventually periodic, with period `p` and preperiod `t`.  (The report states it as: if none
of the first `K` states is halting, the sequence is eventually periodic.)

This is the counting step of the report's Section 4.2: while the robot only meets
internal nodes, its behaviour is autonomous, so it is described by the iteration of a
single function on a set of `K` states, and a pigeonhole argument applies. -/
theorem lemma2 {F : S → S} {σ : S} [Fintype S] {K : ℕ} (hK : Fintype.card S = K) :
    (∃ i : ℕ, i < K ∧ MooreAgent.IsHalt A (iterateF F i σ)) ∨
      (∃ t p : ℕ, t + p ≤ K ∧ 1 ≤ p ∧ iterateF F (t + p) σ = iterateF F t σ) := by
  by_cases hhalt : ∃ i : ℕ, i < K ∧ MooreAgent.IsHalt A (iterateF F i σ)
  · exact Or.inl hhalt
  · refine Or.inr ?_
    -- the `K + 1` values `F^[i] σ` (for `0 ≤ i ≤ K`) cannot all be distinct
    have hnotinj : ¬ Function.Injective (fun i : Fin (K + 1) => iterateF F i.val σ) := by
      intro hinj
      have h := Fintype.card_le_of_injective (fun i : Fin (K + 1) => iterateF F i.val σ) hinj
      rw [Fintype.card_fin] at h
      omega
    rw [Function.not_injective_iff] at hnotinj
    obtain ⟨i, j, heq, hij⟩ := hnotinj
    -- let `t` be the smaller of the two indices and `p` their difference
    by_cases hlt : i.val < j.val
    · refine ⟨i.val, j.val - i.val, ?_, ?_, ?_⟩
      · omega
      · omega
      · rw [show i.val + (j.val - i.val) = j.val by omega, heq.symm]
    · by_cases hlt2 : j.val < i.val
      · refine ⟨j.val, i.val - j.val, ?_, ?_, ?_⟩
        · omega
        · omega
        · rw [show j.val + (i.val - j.val) = i.val by omega, heq]
      · exfalso
        have : i.val = j.val := by omega
        exact hij (Fin.ext this)

end MobilityMatters.Theorems.TreesKnownN
