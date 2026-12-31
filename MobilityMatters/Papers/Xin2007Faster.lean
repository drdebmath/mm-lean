module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Range
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Faster Treasure Hunt and Better Strongly Universal Exploration Sequences (Qin Xin)

Qin Xin, *Faster Treasure Hunt and Better Strongly Universal Exploration Sequences*,
arXiv:1204.5442 (a preliminary version appeared in ISAAC 2007, pp. 549–560).
The PDF is `papers/Xin2007Faster.arxiv.pdf`.

## What is formalised

* the model of Sections 1–3: a finite, connected, `d`-regular port-labelled graph, the agent
  *with backtracking* (it learns the number of the edge by which it entered a node), the
  deterministic solution `f(d, t, T)` of Section 2 and the run it defines, the walk defined by an
  exploration sequence and a starting edge, the UES (Definition 1) and the SUES (Definition 2);
* the two claims of Section 3.1.1: the walk of `τ` is backtracked by `0τ^{-1}0`
  (`retrace_ends`), and `0τ^{-1}`, started from the last edge of the walk of `τ`, is a UES
  whenever `τ` is (`inv_isUES`);
* the two steps of the proofs of Theorems 2 and 3 that do not depend on Lemmas 1, 2, 4, 5:
  "the left parts are `U_n`" (`left_parts_visit`, `build_isUES`: inserting blocks of the form
  `S 0S^{-1}0` between the symbols of `U_n` keeps every node the walk of `U_n` visits), and the
  final step "every window contains a UES, hence every window is a UES" (`windows_are_SUES`);
* the claim of p. 10 that an SUES solves the treasure hunt: the seeking robot that runs an SUES
  with cover time `p` finds the treasure within `p(n)` steps of the treasure's activation, in
  every connected `d`-regular graph of `n` nodes (`sues_finds_treasure`).

The paper's numbered results (Lemmas 1–5, Theorems 2–4) are **not stated** here: they depend on
the construction of Section 3.1.2 / 3.2.2, whose three requirements (the rule for `r_i`, the
symmetry `r_i = r_{n-i}`, and "`S_k` is a prefix of `S_n`") are not consistent with one another
under any reading we could find (see *Gaps* below), so we could not fix one faithful definition
of `S_n`.

## The model

* the **graph** (Section 1): finite, connected, undirected, `d`-regular; the edges at each node
  are numbered `0, …, d-1`, not consistently at the two ends.  `PortGraph d V` gives, for the port
  `p` of `v`, the other end `far v p` and its number `back v p` there (`matched`); a port is not
  matched with itself (`noFix`).  Loops and parallel edges are allowed (the paper does not exclude
  them, and the UES literature it cites works with regular multigraphs);
* the **agent with backtracking** (Sections 1–2): it is told the degree and the number of the
  edge by which it entered the current node; a deterministic solution is a function
  `f(d, t, T)`, where `T` is the list of the numbers of the entry edges so far (`Solution`, `run`);
* the **walk of a sequence** (Section 3): from the starting edge `e₀ = (v₋₁, v₀)`, if the agent
  entered the current node by its `s`-th edge, it leaves by the `(s + τ_i)`-th edge (mod `d`).  The
  state of the agent is the pair (node, number of the entry edge); a starting edge is any state;
* **visits** (Definition 1): we count `v₀, v₁, …, v_k` as visited, not `v₋₁` (the paper's walk
  is `v₋₁, v₀, …, v_k`; requiring `v₀, …, v_k` is the stronger reading);
* **the treasure** (Section 2): a static object at a node, activated at a time `δ` chosen by
  the adversary; the robot finds it at the first time `t ≥ δ` at which it is at its node.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §1–2, the graph, the agent with backtracking, `f(d,t,T)` | `PortGraph`, `PortGraph.Connected`, `Solution`, `run` | DEFINED |
| §3, the walk of a sequence from a starting edge | `step`, `walk`, `endState`, `visited` | DEFINED |
| Definition 1, p. 5 (UES) | `IsUES` | DEFINED |
| Definition 2, p. 5 (SUES with cover time `p`) | `IsSUES`, `IsUESOfSize`, `Window` | DEFINED |
| §3.1.1, p. 6: `τ^{-1}`, `τ_i^{-1} = d - τ_i` | `invSeq`, `retrace` | DEFINED |
| §3.1.1, p. 6: "a walk defined by `τ` can be backtracked by executing `0τ^{-1}0`" | `retrace_ends`, `block_isStatePreserving` | PROVED |
| §3.1.1, p. 6: "if `τ` is a UES …, then so is `0τ^{-1}` starting with the last edge defined by `τ`" | `inv_isUES` | PROVED |
| Theorem 1, p. 5 (Reingold) | — | NOT STATED (cited result) |
| §3.1.2 / §3.2.2: `r_i` and `S_n` | `r`, `build` | DEFINED (partial: the rule for `r_i` and the interleaving only; the symmetry `r_i = r_{n-i}` and the prefix convention are not modelled, see Gap 1) |
| (auxiliary) length of the interleaving | `build_length`, `S_length` | auxiliary identity, not a statement of the paper |
| proofs of Theorems 2 and 3, p. 9 and p. 13: "the left parts are `U_n`" | `left_parts_visit`, `build_isUES` | PROVED (a step of the proofs) |
| proofs of Theorems 2 and 3: a window that contains a UES is a UES, so the sequence is an SUES | `supersequence_is_UES`, `windows_are_SUES` | PROVED (a step of the proofs; the window property itself is Lemma 2 / Lemma 5, not proved) |
| p. 10: "the seeking robot just runs the SUES … finds the treasure" | `sues_finds_treasure` | PROVED |
| Lemma 1, p. 7: `\|S_n\| < 258 n` | — | NOT STATED (depends on the construction, Gap 1) |
| Lemma 2, p. 8: the window lemma (`λ = 2`) | — | NOT STATED (as Lemma 1) |
| Theorem 2, p. 9: an SUES with cover time `O(n^{3c/2})` | — | NOT STATED (rests on Lemmas 1 and 2) |
| Lemma 3, p. 10: the golden ball exists | — | NOT STATED |
| Lemma 4, p. 11: `\|S_n\| < ((5+C_finite)/(1-q_g) + C_max) n` | — | NOT STATED (as Lemma 1) |
| Lemma 5, p. 12: the window lemma (general `λ`) | — | NOT STATED (as Lemma 1) |
| Theorem 3, p. 13: an SUES with cover time `O(n^{c(1+1/λ)})` for `n` a power of 2 | — | NOT STATED |
| Theorem 4, p. 14: the same for every `n` | — | NOT STATED |
| Remarks 1 and 2, p. 14 | — | NOT STATED |

Paper statements genuinely proved: 3 claims of the text (`retrace_ends`, `inv_isUES`,
`sues_finds_treasure`) and 2 steps of the proofs of Theorems 2 and 3 (`build_isUES`,
`windows_are_SUES`).  None of the numbered lemmas or theorems is proved.

## Gaps found in the paper (ambiguities of the construction, checked by hand twice)

1. **The construction of `S_n` is not determined by the text.**  Section 3.1.2 asks for three
   things: `r_i = max{2^j : 2^{3j/2} ≤ i}`, `r_i = r_{n-i}`, and "`S_k` is a prefix of `S_n`" for
   powers of two `k < n`.  With `S_n = u₁ B_{r₁} u₂ ⋯ B_{r_{n-1}} u_n` and
   `|B_r| = |S_r 0 S_r^{-1} 0| = 2|S_r| + 2`:
   * `|S_4| = 16` (the paper's value) needs `r₃ = 1`, i.e. the symmetry `r₃ = r₁` (the rule alone
     gives `r₃ = 2`, as `2^{3/2} ≤ 3`); but then `S_4 = u₁B₁u₂B₁u₃B₁u₄` is not a prefix of `S_8`,
     whose block after `u₃` has `r₃ = 2` in either reading;
   * `|S_8| = 46` (the paper's value) needs exactly one block with `r = 2` among the seven
     (`8 + 4a + 14b = 46`, `a + b = 7` gives `b = 1`), while the rule gives `r₃ = r₄ = r₅ = 2`
     (and the symmetry keeps them), i.e. `|S_8| = 66`.
   The bound of Lemma 1 may still hold for a suitable reading; we only record that we could not
   find a reading consistent with all the printed values, and so state none of Lemmas 1, 2, 4, 5.
   (The rule also needs `j ≥ 0`, not `j ∈ ℤ⁺`, for `r₁, r₂` to exist.)

Earlier drafts of this file listed further "errors" (a value 56 in the displayed formula of
Lemma 1, a confusion of size and length of `U_n`, and a false claim about `τ^{-1}`).  They are
withdrawn: the first two came from `pdftotext` dropping exponents (the PDF says `U_n` is a UES
for graphs of size at most `b n^{1/c}`, which is consistent), and the third misread the paper,
which speaks of `0τ^{-1}` started from the last edge — that claim is true and is proved here as
`inv_isUES`.

The generated model of the survey's family `treasure-hunt` is not bridged to this file.
-/

namespace MobilityMatters.Papers.Xin2007Faster

variable {d : ℕ} {V : Type} [Fintype V]

/-! ## The model -/

/-- The **ports** of a node of degree `d` are `0, 1, …, d - 1`, represented by the residues
modulo `d`, so that "leave by the port `entry + σ`" is addition and the paper's inverse
instruction `τ_i^{-1} = d - τ_i` is `-τ_i`. -/
abbrev Port (d : ℕ) := ZMod d

/-- A **finite `d`-regular port-labelled graph** (Section 1).  The port `p` of the node `v` is
matched with the port `back v p` of the node `far v p`; the numbering need not be consistent at
the two ends of an edge; no port is matched with itself. -/
structure PortGraph (d : ℕ) (V : Type) [Fintype V] where
  /-- the node at the other end of the port `p` of the node `v` -/
  far : V → Port d → V
  /-- the number of the edge at its other end -/
  back : V → Port d → Port d
  /-- the two ends of an edge refer to each other -/
  matched : ∀ v p, far (far v p) (back v p) = v ∧ back (far v p) (back v p) = p
  /-- a port is not matched with itself -/
  noFix : ∀ v p, ¬ (far v p = v ∧ back v p = p)

/-- The graph is **connected** (Section 1). -/
def PortGraph.Connected (G : PortGraph d V) : Prop :=
  ∀ u v : V, Relation.ReflTransGen (fun a b => ∃ p, G.far a p = b) u v

/-- The **state** of the agent: the node it occupies and the number of the edge by which it
entered (the model with backtracking).  A starting edge `(v₋₁, v₀)` of Section 3 is a state. -/
abbrev State (_G : PortGraph d V) : Type := V × Port d

/-- One **step**: the agent leaves the current node by the port `entry + σ`. -/
def step (G : PortGraph d V) (s : State G) (σ : Port d) : State G :=
  (G.far s.1 (s.2 + σ), G.back s.1 (s.2 + σ))

/-- The state before the agent entered the current node (the instruction `0`). -/
def prev (G : PortGraph d V) (s : State G) : State G := (G.far s.1 s.2, G.back s.1 s.2)

/-- The **walk** of a list of instructions: the states after each instruction. -/
def walk (G : PortGraph d V) (s : State G) : List (Port d) → List (State G)
  | [] => []
  | σ :: τ => step G s σ :: walk G (step G s σ) τ

/-- The state after the instructions `τ`. -/
def endState (G : PortGraph d V) (s : State G) (τ : List (Port d)) : State G :=
  τ.foldl (step G) s

/-- The **nodes visited** by the walk of `τ` from `s`: `v₀, v₁, …, v_k`. -/
def visited (G : PortGraph d V) (s : State G) (τ : List (Port d)) : List V :=
  (s :: walk G s τ).map Prod.fst

/-- The **inverse** sequence `τ^{-1} = τ_k^{-1} ⋯ τ_1^{-1}` (Section 3.1.1). -/
def invSeq (τ : List (Port d)) : List (Port d) := τ.reverse.map (fun σ => -σ)

/-- The **backtracking sequence** `0 τ^{-1} 0` (Section 3.1.1). -/
def retrace (τ : List (Port d)) : List (Port d) := (0 :: invSeq τ) ++ [0]

/-- `υ` is a **contiguous subsequence** of `τ`. -/
def IsSublist (υ τ : List (Port d)) : Prop := ∃ l r, τ = l ++ υ ++ r

/-- A **deterministic solution with backtracking** (Section 2): `f d t T` is the number of the
edge by which the robot leaves its node at the `t`-th time unit since its activation, where `d`
is the degree and `T` the list of the numbers of the edges by which it entered the nodes so far.
(The ports `0, …, d-1` are the residues modulo `d`.) -/
structure Solution (d : ℕ) where
  /-- the instruction of the robot -/
  f : ℕ → ℕ → List (Port d) → Port d

/-- The **run** of a solution from the node `v`: the node and the list `T` of entry edges after
`t` time units. -/
def run (G : PortGraph d V) (Sol : Solution d) (v : V) : ℕ → V × List (Port d)
  | 0 => (v, [])
  | t + 1 =>
      let x := run G Sol v t
      let p := Sol.f d t x.2
      (G.far x.1 p, x.2 ++ [G.back x.1 p])

/-! ## The sequences of the paper -/

/-- **Definition 1 (UES).**  `τ` is a universal exploration sequence for `d`-regular graphs of
size at most `n` if, for every connected `d`-regular graph on at most `n` vertices, every
numbering of its edges and every starting edge, the walk visits all the vertices. -/
def IsUES (d n : ℕ) (τ : List (Port d)) : Prop :=
  ∀ (V : Type) [Fintype V] (G : PortGraph d V), G.Connected → Fintype.card V ≤ n →
    ∀ (s : State G) (v : V), v ∈ visited G s τ

/-- The same, for the graphs of size exactly `n` (the form used in Definition 2). -/
def IsUESOfSize (d n : ℕ) (τ : List (Port d)) : Prop :=
  ∀ (V : Type) [Fintype V] (G : PortGraph d V), G.Connected → Fintype.card V = n →
    ∀ (s : State G) (v : V), v ∈ visited G s τ

/-- The window of length `p` of an infinite sequence, starting at the index `k`. -/
def Window (σ : ℕ → Port d) (k p : ℕ) : List (Port d) := (List.range p).map (fun j => σ (k + j))

/-- **Definition 2 (SUES).**  `σ` is a strongly universal exploration sequence for `d`-regular
graphs with cover time `p` if, for every `n ≥ 1`, every contiguous subsequence of length `p(n)`
is a UES for `d`-regular graphs of size `n`. -/
def IsSUES (d : ℕ) (σ : ℕ → Port d) (p : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, IsUESOfSize d n (Window σ k (p n))

lemma IsUES.ofSize {d n : ℕ} {τ : List (Port d)} (h : IsUES d n τ) : IsUESOfSize d n τ := by
  intro V _ G hc hcard s v
  exact h V G hc hcard.le s v

/-! ## Step 1: one step and its undo -/

lemma port_add_neg (d : ℕ) (p σ : Port d) : p + σ + (-σ) = p := by
  rw [add_assoc, add_neg_cancel, add_zero]

/-- After the instruction `σ`, the instruction `0` brings the agent back. -/
lemma step_step_zero (G : PortGraph d V) (s : State G) (σ : Port d) :
    step G (step G s σ) 0 = (s.1, s.2 + σ) := by
  rcases s with ⟨v, p⟩
  obtain ⟨h1, h2⟩ := G.matched v (p + σ)
  simp [step]
  exact ⟨h1, h2⟩

lemma step_prev_zero (G : PortGraph d V) (s : State G) : step G (prev G s) 0 = s := by
  rcases s with ⟨v, p⟩
  obtain ⟨h1, h2⟩ := G.matched v p
  simp [prev, step]
  exact ⟨h1, h2⟩

/-- The undo of one step, in the form used by the induction. -/
lemma undo_step' (G : PortGraph d V) (s : State G) (σ : Port d) :
    step G (prev G (step G s σ)) (-σ) = prev G s := by
  rcases s with ⟨v, p⟩
  obtain ⟨h1, h2⟩ := G.matched v (p + σ)
  have hprev : prev G (step G (v, p) σ) = (v, p + σ) := by
    simp [prev, step]
    exact ⟨h1, h2⟩
  rw [hprev]
  simp [prev, step]

/-! ## Step 2: Section 3.1.1 -/

lemma endState_append (G : PortGraph d V) (s : State G) (l l' : List (Port d)) :
    endState G s (l ++ l') = endState G (endState G s l) l' := by
  induction l generalizing s with
  | nil => simp [endState]
  | cons σ l ih => simp [endState]

lemma endState_cons (G : PortGraph d V) (s : State G) (σ : Port d) (l : List (Port d)) :
    endState G s (σ :: l) = endState G (step G s σ) l := by
  simp [endState]

lemma walk_append (G : PortGraph d V) (s : State G) (l l' : List (Port d)) :
    walk G s (l ++ l') = walk G s l ++ walk G (endState G s l) l' := by
  induction l generalizing s with
  | nil => simp [walk, endState]
  | cons σ l ih =>
      rw [List.cons_append, walk, ih, endState_cons]
      rfl

lemma visited_cons (G : PortGraph d V) (s : State G) (σ : Port d) (l : List (Port d)) :
    visited G s (σ :: l) = s.1 :: visited G (step G s σ) l := by
  simp [visited, walk]

lemma mem_visited_self (G : PortGraph d V) (s : State G) (l : List (Port d)) :
    s.1 ∈ visited G s l := by
  simp [visited]

/-- The state reached is the last state of a non-empty walk. -/
lemma walk_last_mem (G : PortGraph d V) (s : State G) (l : List (Port d)) (h : l ≠ []) :
    endState G s l ∈ walk G s l := by
  induction l generalizing s with
  | nil => contradiction
  | cons σ l ih =>
    cases l with
    | nil => simp [endState, walk]
    | cons τ l =>
      rw [endState_cons, walk]
      exact List.mem_cons_of_mem _ (ih (step G s σ) (by simp))

/-- The node reached by the walk is visited. -/
lemma endState_mem_visited (G : PortGraph d V) (s : State G) (l : List (Port d)) :
    (endState G s l).1 ∈ visited G s l := by
  by_cases hl : l = []
  · subst hl; simp [endState, visited]
  · exact List.mem_map_of_mem (List.mem_cons_of_mem _ (walk_last_mem G s l hl))

/-- Visits of the first part of a walk are visits of the whole walk. -/
lemma visited_append_left (G : PortGraph d V) (s : State G) (l l' : List (Port d)) (v : V)
    (h : v ∈ visited G s l) : v ∈ visited G s (l ++ l') := by
  unfold visited at *
  rw [walk_append]
  simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at *
  tauto

/-- Visits of the second part of a walk are visits of the whole walk. -/
lemma visited_append_right (G : PortGraph d V) (s : State G) (l l' : List (Port d)) (v : V)
    (h : v ∈ visited G (endState G s l) l') : v ∈ visited G s (l ++ l') := by
  unfold visited at *
  rw [walk_append]
  simp only [List.map_cons, List.map_append, List.mem_cons, List.mem_append] at *
  rcases h with h | h
  · subst h
    have := endState_mem_visited G s l
    unfold visited at this
    simp only [List.map_cons, List.mem_cons] at this
    tauto
  · tauto

/-- The walk of `0 τ^{-1}` from the end of the walk of `τ` ends at `prev s` (the edge `ẽ₀`). -/
lemma inv_ends (G : PortGraph d V) (τ : List (Port d)) (s : State G) :
    endState G (endState G s τ) (0 :: invSeq τ) = prev G s := by
  induction τ generalizing s with
  | nil => simp [endState, invSeq, prev, step]
  | cons σ τ ih =>
    have hsplit : 0 :: invSeq (σ :: τ) = (0 :: invSeq τ) ++ [-σ] := by simp [invSeq]
    rw [hsplit, endState_cons, endState_append, ih (step G s σ)]
    simp only [endState, List.foldl_cons, List.foldl_nil]
    exact undo_step' G s σ

/-- **Section 3.1.1: the walk of `τ` is backtracked by `0τ^{-1}0`.**  Started from the end of
the walk of `τ`, the walk of `0τ^{-1}0` ends at the starting edge of the walk of `τ`. -/
theorem retrace_ends (G : PortGraph d V) (s : State G) (τ : List (Port d)) :
    endState G (endState G s τ) (retrace τ) = s := by
  rw [retrace, endState_append, inv_ends G τ s]
  simp [endState, step_prev_zero]

/-- The block `τ 0τ^{-1}0` returns the agent to its state. -/
theorem block_isStatePreserving (G : PortGraph d V) (s : State G) (τ : List (Port d)) :
    endState G s (τ ++ retrace τ) = s := by
  rw [endState_append, retrace_ends]

/-- The walk of `0τ^{-1}` from the end of the walk of `τ` visits every node the walk of `τ`
visits (it runs through `v_k, v_{k-1}, …, v₀, v₋₁`). -/
lemma inv_visits (G : PortGraph d V) (τ : List (Port d)) (s : State G) (v : V)
    (h : v ∈ visited G s τ) : v ∈ visited G (endState G s τ) (0 :: invSeq τ) := by
  induction τ generalizing s with
  | nil =>
    simp only [visited, walk, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h
    subst h
    simp [visited, walk, endState, invSeq]
  | cons σ τ ih =>
    rw [visited_cons] at h
    have hsplit : 0 :: invSeq (σ :: τ) = (0 :: invSeq τ) ++ [-σ] := by simp [invSeq]
    rw [endState_cons, hsplit]
    rcases List.mem_cons.mp h with h | h
    · -- `s.1` is the node where `0 τ'^{-1}` ends
      apply visited_append_left
      have hend := inv_ends G τ (step G s σ)
      have hnode : (prev G (step G s σ)).1 = s.1 := by
        obtain ⟨h1, _⟩ := G.matched s.1 (s.2 + σ)
        simpa [prev, step] using h1
      have := endState_mem_visited G (endState G (step G s σ) τ) (0 :: invSeq τ)
      rw [hend, hnode] at this
      rw [h]; exact this
    · exact visited_append_left G _ _ _ v (ih (step G s σ) h)

/-- **Section 3.1.1: "if `τ` is a universal exploration sequence for graphs with size at most
`n`, then so is `0τ^{-1}` starting with the last edge defined by `τ`."** -/
theorem inv_isUES {n : ℕ} (τ : List (Port d)) (h : IsUES d n τ) :
    ∀ (V : Type) [Fintype V] (G : PortGraph d V), G.Connected → Fintype.card V ≤ n →
      ∀ (s : State G) (v : V), v ∈ visited G (endState G s τ) (0 :: invSeq τ) := by
  intro V _ G hc hcard s v
  exact inv_visits G τ s v (h V G hc hcard s v)

/-! ## Step 3: the construction of the paper -/

/-- The **index rule** of Sections 3.1.2 / 3.2.2: `r λ i` is the largest `2^j` (`j ≥ 0`) with
`2^((λ+1) j / λ) ≤ i`, in the integer form `(2^j)^(λ+1) ≤ i^λ`.  The paper's further
requirement `r_i = r_{n-i}` is **not** part of this definition (see Gap 1). -/
def r (lam i : ℕ) : ℕ :=
  if hi : 1 ≤ i then
    2 ^ ((Finset.range (i + 1)).filter fun j => (2 ^ j) ^ (lam + 1) ≤ i ^ lam).max' (by
      refine ⟨0, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show (2 ^ 0) ^ (lam + 1) = 1 by simp, ← Nat.sub_add_cancel hi]
      exact Nat.one_le_pow' lam (i - 1))
  else 1

lemma r_pos (lam i : ℕ) : 1 ≤ r lam i := by
  unfold r
  split
  · simp [Nat.one_le_pow]
  · simp

/-- The **interleaving** of Sections 3.1.2 / 3.2.2: the first `n` symbols of `U`, with the
block `B i` after the `(i+1)`-th symbol, for `i < n - 1`.  For the paper's `S_n` the block is
`S_{r_{i+1}} 0 S_{r_{i+1}}^{-1} 0`. -/
def build (U : List (Port d)) (B : ℕ → List (Port d)) : ℕ → List (Port d)
  | 0 => []
  | n + 1 =>
      (U.getD 0 0) :: ((if 1 < n + 1 then B 0 else []) ++ build U.tail (fun i => B (i + 1)) n)

lemma sum_range_shift (f : ℕ → ℕ) (n : ℕ) :
    (∑ i ∈ Finset.range n, f (i + 1)) + f 0 = ∑ i ∈ Finset.range (n + 1), f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    omega

/-- (Auxiliary) the length of the interleaving. -/
lemma build_length : ∀ (U : List (Port d)) (B : ℕ → List (Port d)) (n : ℕ),
    (build U B n).length = n + ∑ i ∈ Finset.range (n - 1), (B i).length := by
  intro U B n
  induction n generalizing U B with
  | zero => simp [build]
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      simp [build]
    · have hrec : (build U.tail (fun i => B (i + 1)) n).length
          = n + ∑ i ∈ Finset.range (n - 1), (B (i + 1)).length := ih (U.tail) (fun i => B (i + 1))
      rw [build]
      simp only [List.length_cons, List.length_append]
      simp only [show (1 < n + 1) = True from eq_true (by omega), ite_true]
      rw [hrec]
      have hn1 : n + 1 - 1 = n := by omega
      rw [hn1]
      have hshift : (∑ i ∈ Finset.range (n - 1), (B (i + 1)).length) + (B 0).length
          = ∑ i ∈ Finset.range n, (B i).length := by
        have h := sum_range_shift (fun j => (B j).length) (n - 1)
        rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
      omega

/-- (Auxiliary) with blocks `S_{r i} 0 S_{r i}^{-1} 0`, the length is
`n + 2 ∑_{i<n-1} (|S_{r i}| + 1)`. -/
lemma S_length (U : List (Port d)) (S : ℕ → List (Port d)) (r : ℕ → ℕ) (n : ℕ) :
    (build U (fun i => S (r i) ++ retrace (S (r i))) n).length
      = n + 2 * ∑ i ∈ Finset.range (n - 1), ((S (r i)).length + 1) := by
  rw [build_length]
  have hblk : ∀ i ∈ Finset.range (n - 1),
      ((S (r i)) ++ retrace (S (r i))).length = 2 * ((S (r i)).length + 1) := by
    intro i _
    have h1 : (retrace (S (r i))).length = (S (r i)).length + 2 := by
      simp [retrace, invSeq]
    rw [List.length_append, h1]
    omega
  rw [Finset.sum_congr rfl (fun i hi => hblk i hi), Finset.mul_sum]

/-- Visits after a state-preserving prefix. -/
lemma visited_after_loop (G : PortGraph d V) (s : State G) (A l : List (Port d))
    (hA : endState G s A = s) (v : V) (h : v ∈ visited G s l) : v ∈ visited G s (A ++ l) := by
  apply visited_append_right
  rw [hA]; exact h

/-- **"The left parts are `U_n`"** (the proofs of Theorems 2 and 3): if every inserted block
returns the agent to its state, the walk of the interleaving visits every node that the walk of
the first `n` symbols of `U` visits. -/
theorem left_parts_visit (G : PortGraph d V) :
    ∀ (n : ℕ) (U : List (Port d)) (B : ℕ → List (Port d)),
      (∀ i (s : State G), endState G s (B i) = s) →
      ∀ (s : State G) (v : V), v ∈ visited G s (U.take n) → v ∈ visited G s (build U B n) := by
  intro n
  induction n with
  | zero =>
    intro U B _ s v h
    simpa [build, visited, walk] using h
  | succ n ih =>
    intro U B hB s v h
    cases U with
    | nil =>
      simp only [List.take_nil, visited, walk, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at h
      subst h
      exact mem_visited_self G s _
    | cons u U' =>
      rw [List.take_succ_cons, visited_cons] at h
      rw [build]
      simp only [List.getD_cons_zero, List.tail_cons]
      rw [visited_cons]
      rcases List.mem_cons.mp h with h | h
      · exact List.mem_cons.mpr (Or.inl h)
      · refine List.mem_cons_of_mem _ ?_
        have hpre : endState G (step G s u) (if 1 < n + 1 then B 0 else []) = step G s u := by
          split
          · exact hB 0 _
          · simp [endState]
        exact visited_after_loop G _ _ _ hpre v
          (ih U' (fun i => B (i + 1)) (fun i s => hB (i + 1) s) _ v h)

/-- **The interleaving of a UES with blocks `S 0S^{-1}0` is a UES** (the proofs of Theorems 2
and 3: `S_n` is a UES for the graphs for which `U_n` is one). -/
theorem build_isUES {m n : ℕ} (U : List (Port d)) (S : ℕ → List (Port d))
    (hU : IsUES d m (U.take n)) :
    IsUES d m (build U (fun i => S i ++ retrace (S i)) n) := by
  intro V _ G hc hcard s v
  exact left_parts_visit G n U _ (fun i s => block_isStatePreserving G s (S i)) s v
    (hU V G hc hcard s v)

/-! ## Step 4: a UES inside a window -/

/-- The visits of a contiguous part, started where the walk reaches it, are visits of the
whole walk. -/
lemma visited_sublist (G : PortGraph d V) (s : State G) (l υ r : List (Port d)) (v : V)
    (h : v ∈ visited G (endState G s l) υ) : v ∈ visited G s (l ++ υ ++ r) :=
  visited_append_left G s _ r v (visited_append_right G s l υ v h)

lemma IsUES_mono {d n m : ℕ} (τ : List (Port d)) (h : m ≤ n) (hUES : IsUES d n τ) :
    IsUES d m τ := by
  intro V _ G hc hcard s v
  exact hUES V G hc (by omega) s v

/-- A sequence that contains a contiguous UES is a UES. -/
theorem supersequence_is_UES (d n : ℕ) (τ υ : List (Port d)) (h : IsSublist υ τ)
    (hυ : IsUES d n υ) : IsUES d n τ := by
  intro V _ G hc hcard s v
  obtain ⟨l, r, rfl⟩ := h
  exact visited_sublist G s l υ r v (hυ V G hc hcard _ v)

/-- **The last step of the proofs of Theorems 2 and 3.**  If every window of length `p(n)`
contains a contiguous UES for graphs of size at most `n` (this is what Lemma 2 / Lemma 5
provide, not proved here), the sequence is an SUES with cover time `p`. -/
theorem windows_are_SUES (d : ℕ) (σ : ℕ → Port d) (p : ℕ → ℕ)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ, ∃ υ : List (Port d), IsSublist υ (Window σ k (p n))
      ∧ IsUES d n υ) :
    IsSUES d σ p := by
  intro n hn k
  obtain ⟨υ, hsub, hυ⟩ := h n hn k
  exact (supersequence_is_UES d n _ υ hsub hυ).ofSize

/-! ## Step 5: an SUES solves the treasure hunt (p. 10) -/

lemma window_succ (σ : ℕ → Port d) (k m : ℕ) :
    Window σ k (m + 1) = Window σ k m ++ [σ (k + m)] := by
  simp [Window, List.range_succ]

lemma window_add (σ : ℕ → Port d) (a b : ℕ) :
    Window σ 0 (a + b) = Window σ 0 a ++ Window σ a b := by
  induction b with
  | zero => simp [Window]
  | succ b ih =>
    rw [← Nat.add_assoc, window_succ, ih, window_succ, List.append_assoc]
    simp

lemma window_take (σ : ℕ → Port d) (k p j : ℕ) (hj : j ≤ p) :
    (Window σ k p).take j = Window σ k j := by
  rw [Window, Window, ← List.map_take, List.take_range, Nat.min_eq_left hj]

/-- A visited node is the node reached after some prefix. -/
lemma mem_visited_take (G : PortGraph d V) :
    ∀ (τ : List (Port d)) (s : State G) (v : V), v ∈ visited G s τ →
      ∃ j ≤ τ.length, (endState G s (τ.take j)).1 = v := by
  intro τ
  induction τ with
  | nil =>
    intro s v h
    simp only [visited, walk, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h
    exact ⟨0, le_refl _, by simp [endState, h]⟩
  | cons σ τ ih =>
    intro s v h
    rw [visited_cons] at h
    rcases List.mem_cons.mp h with h | h
    · exact ⟨0, Nat.zero_le _, by simp [endState, h]⟩
    · obtain ⟨j, hj, hv⟩ := ih (step G s σ) v h
      exact ⟨j + 1, by simp; omega, by rw [List.take_succ_cons, endState_cons]; exact hv⟩

/-- The robot that **runs the sequence `σ`** with backtracking: it leaves by the edge
`entry + σ_t` (the entry of the activation node is taken to be `0`, i.e. some starting edge). -/
def seqSolution (σ : ℕ → Port d) : Solution d :=
  ⟨fun _ t T => T.getLast?.getD 0 + σ t⟩

/-- The run of `seqSolution σ` is the walk of `σ` from the starting edge `(v, 0)`. -/
lemma run_seq (G : PortGraph d V) (σ : ℕ → Port d) (v : V) :
    ∀ t, (run G (seqSolution σ) v t).1 = (endState G (v, 0) (Window σ 0 t)).1 ∧
      (run G (seqSolution σ) v t).2.getLast?.getD 0 = (endState G (v, 0) (Window σ 0 t)).2 := by
  intro t
  induction t with
  | zero => simp [run, endState, Window]
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [window_succ, endState_append]
    simp only [run, seqSolution, endState, List.foldl_cons, List.foldl_nil, step,
      List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.getD_some]
    simp only [endState, seqSolution] at h1 h2
    rw [h1, h2]
    simp

/-- **p. 10: an SUES solves the treasure hunt with backtracking.**  If `σ` is an SUES with
cover time `p`, the robot that runs `σ` finds a treasure placed at any node `w` and activated at
any time `δ`, within `p(n)` time units of `δ`, in every connected `d`-regular graph of `n`
nodes, from any starting node. -/
theorem sues_finds_treasure (σ : ℕ → Port d) (p : ℕ → ℕ) (hS : IsSUES d σ p)
    (G : PortGraph d V) (hc : G.Connected) (v₀ w : V) (δ : ℕ) :
    ∃ t, δ ≤ t ∧ t ≤ δ + p (Fintype.card V) ∧ (run G (seqSolution σ) v₀ t).1 = w := by
  have hn : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
  set s := endState G (v₀, 0) (Window σ 0 δ) with hs
  have hw := hS (Fintype.card V) hn δ V G hc rfl s w
  obtain ⟨j, hj, hv⟩ := mem_visited_take G _ s w hw
  have hjp : j ≤ p (Fintype.card V) := by simpa [Window] using hj
  refine ⟨δ + j, by omega, by omega, ?_⟩
  rw [(run_seq G σ v₀ (δ + j)).1, window_add, endState_append, ← hs,
    ← window_take σ δ _ j hjp]
  exact hv

end MobilityMatters.Papers.Xin2007Faster

#print axioms MobilityMatters.Papers.Xin2007Faster.retrace_ends
#print axioms MobilityMatters.Papers.Xin2007Faster.inv_isUES
#print axioms MobilityMatters.Papers.Xin2007Faster.build_isUES
#print axioms MobilityMatters.Papers.Xin2007Faster.windows_are_SUES
#print axioms MobilityMatters.Papers.Xin2007Faster.sues_finds_treasure
