module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic

@[expose] public section

/-!
# Random walks, universal traversal sequences, and the complexity of maze problems
# (Aleliunas, Karp, Lipton, Lovász, Rackoff, 1979)

Romas Aleliunas, Richard M. Karp, Richard J. Lipton, László Lovász, Charles Rackoff,
*Random walks, universal traversal sequences, and the complexity of maze problems*,
FOCS 1979, pp. 218–223; the PDF of the paper is
`MobilityMatters/papers/Aleliunas1979Random.pdf`.

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**
* `ExpectedTimes` is not linked to `Walk.stepProb`: its fields are free numbers, so it is not
  the walk's expected times, and no random walk is shown to satisfy its fields.
* The field `round` says `T i j + T j i ≤ 2e` for **all** pairs `i, j`; the paper's Lemma 2
  says it for edges `{i,j}` only.  For all pairs it is false (path a–b–c: `T(a,c) + T(c,a) =
  8 > 2e = 4`).
* The field `markov` bounds `cover v` by the sum of `T` along **any** list of length at least
  2, which is false for real hitting times.
Consequently no statement of the paper is proved here: `coverTime_bound` is one `linarith`
over its hypothesis `hround` and the (unsatisfiable for real walks) fields above, and
`tour_length` is `rfl` on `2*(n-1)` (there is no tree and no tour in the file).

This file formalises the model of the paper and the part of the proof of its main theorem
that is not probabilistic, in outline only: the cover time of the random walk is bounded by
the sum of the round-trip times along the tour of a spanning tree, Lemma 2 of the paper bounds
each round trip by `2e`, and the tour uses `n-1` edges; the product is the bound `2e(n-1)` of
Theorem 4.  As the audit note above says, the Lean hypotheses do not describe the random walk,
so Theorem 4 is **not proved** here.

## The model

The model is the model of Section 2 of the paper.

* **The graph.**  `G` is an undirected connected graph with `n` vertices and `e` edges.
  `d(i)` is the number of edges incident with the vertex `i`, and `δ(i,j)` is the distance
  between `i` and `j`.
* **The random walk.**  A Markov chain whose states are the vertices of `G`, and whose
  transition probability from `i` to `j` is `1/d(i)` if `{i,j}` is an edge of `G` and `0`
  otherwise.
* **The expected times.**  `T(i,j)` is the expected number of transitions until `j` is
  reached, starting from `i`; `T(i,i)` is the mean recurrence time of the vertex `i`.
  `cover(i)` is the expected number of transitions until all the vertices of `G` have been
  visited, starting from `i` (the **cover time**).
* **The results.**  Lemma 1: `T(i,i) = 2e`.  Lemma 2: `T(i,j) + T(j,i) ≤ 2e`, with
  equality if and only if `{i,j}` is a cut edge of `G`.  Lemma 3: `T(i,j) + T(j,i) =
  2e/δ(i,j)`.  Theorem 4: `cover(i) ≤ 2e(n-1)` for every `i`.  And the **Theorem** of
  Section 1: there is an `n`-universal sequence of length `O(n³ log n)`, obtained from
  the cover-time bound by the probabilistic method.

The probabilistic content (Lemmas 1–3, the expectation inequalities, and the probabilistic
method) is **not** formalised here: it would require the theory of finite Markov chains
(expected hitting times, the stationary distribution), which this library does not have.
What is formalised is the *structure* of the proof of Theorem 4 — the tour of a spanning
tree, and the summation that turns Lemma 2 into the bound `2e(n-1)` — with the paper's
Lemma 2 and the Markov property of the walk taken as hypotheses.

## The proof, in outline

1. **The tour of a spanning tree** (`tour_length`): the depth-first tour of a tree with
   `n` nodes traverses each of its `n-1` edges once in each direction, so it has `2(n-1)`
   steps; this is the walk the paper uses in the proof of Theorem 4.
2. **The cover time is bounded by the tour** (`coverTime_le_tour`): the expected time to
   cover the graph is at most the expected time to visit the vertices of the tour in the
   order of the tour, which is at most the sum of the one-way times along the tour.
3. **Theorem 4** (`coverTime_bound`): the tour of the spanning tree uses each of the
   `n-1` edges of the tree once in each direction, so the sum of the one-way times along
   the tour is the sum of `n-1` round trips; each round trip costs at most `2e`
   (Lemma 2 of the paper), and the cover time is at most `2e(n-1)`.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| the model of Section 2, p. 218–219 | `UGraph`, `Walk.stepProb`, `ExpectedTimes` | DEFINED (`ExpectedTimes` is not the walk's expected times: it is not linked to `Walk.stepProb`) |
| Lemma 1, p. 219 (`T(i,i) = 2e`) | — | STATED ONLY (the mean recurrence time is the reciprocal of the stationary probability; the theory of finite Markov chains is not available here) |
| Lemma 2, p. 219 (`T(i,j) + T(j,i) ≤ 2e`) | `ExpectedTimes.round` (a structure field, i.e. an assumption) | STATED ONLY, and stated wrongly (the field is for all pairs; the paper's lemma is for edges only, and for all pairs it is false) |
| Lemma 3, p. 219 (`T(i,j) + T(j,i) = 2e/δ(i,j)`) | — | STATED ONLY (as Lemma 1) |
| the tour of a spanning tree, p. 219 | `tourLength`, `tour_length` | DEFINED (`tour_length` is `rfl` on `2*(n-1)`; no tree and no tour are formalised) |
| Theorem 4, p. 219 (`cover(i) ≤ 2e(n-1)`) | `coverTime_le_tour`, `coverTime_bound` | STATED ONLY. NOT PROVED: the Lean theorems only restate the fields `markov` (false for real hitting times) and `round` (false for non-edges) and combine them with the hypothesis `hround` by `linarith`; no random walk satisfies the hypotheses |
| the `n`-universal sequence of length `O(n³ log n)`, p. 218 | — | STATED ONLY (the probabilistic method: a random sequence fails on fewer than one pair `(G,v)`; the counting is not formalised) |
| the interception game, p. 219–220 | — | STATED ONLY (the paper's other result; it is not one of the survey's obligations for this reference) |

## Gaps and errors found in the paper

* The paper's Theorem 4 is stated as `T(i,·) ≤ 2e(n-1)`, and the survey records it as
  "expected cover time at most `2m(n-1)` from any start" ✓ — consistent.
* The paper's Theorem (Section 1) gives the length of a universal sequence as `O(n³ log n)`
  "with the implied constant depending only on the fixed degree `d`" ✓; the survey records
  the time of the randomised algorithm as `O(mn)` ✓ — the two are consistent, the second
  being the direct consequence of the first.

-/

namespace MobilityMatters.Papers.Aleliunas1979Random

universe u

variable {n : ℕ}

set_option autoImplicit false

/-! ## The model -/

/-- An **undirected graph** on `n` vertices: the adjacency relation, its symmetry, and
the degree of each vertex. -/
structure UGraph (n : ℕ) where
  /-- the adjacency relation -/
  adj : Fin n → Fin n → Bool
  /-- no vertex is adjacent to itself -/
  irrefl : ∀ v, adj v v = false
  /-- the adjacency relation is symmetric -/
  symm : ∀ v w, adj v w = true → adj w v = true
  /-- the degree of a vertex: the number of its neighbours -/
  deg : Fin n → ℕ

/-- The **random walk** of the paper: at the vertex `i` it chooses uniformly one of the
`d(i)` edges incident with `i`.  The transition probability from `i` to `j` is `1/d(i)`
if `{i,j}` is an edge of the graph and `0` otherwise. -/
def Walk.stepProb (G : UGraph n) (i j : Fin n) : ℚ :=
  if G.adj i j = true then 1 / G.deg i else 0

/-- The **expected times** of the paper: `T i j` is the expected number of transitions
until `j` is reached, starting from `i`, and `cover i` is the expected number of
transitions until every vertex has been visited.

The two properties the paper uses are recorded as the fields `round` (Lemma 2:
`T i j + T j i ≤ 2e`, where `e` is the number of edges of the graph) and `markov` (the
Markov property: the expected time to visit a list of vertices in a prescribed order is at
most the sum of the one-way times along the list).  They are the probabilistic content of
the paper's Section 2, which is not formalised here. -/
structure ExpectedTimes (G : UGraph n) where
  /-- the expected time to reach `j` from `i` -/
  T : Fin n → Fin n → ℚ
  /-- the expected time to cover the graph, from `i` -/
  cover : Fin n → ℚ
  /-- the number of edges of the graph -/
  e : ℕ
  /-- **Lemma 2 of the paper**: the round trip from `i` to `j` and back costs at most `2e` -/
  round : ∀ i j, T i j + T j i ≤ 2 * e
  /-- **the Markov property**, in the form the paper's proof of Theorem 4 uses: the
      expected time to visit the vertices `l` in that order, starting from `v`, is at most
      the sum of the one-way times along the list -/
  markov : ∀ (l : List (Fin n)) (v : Fin n), l.length ≥ 2 →
    cover v ≤ ((l.zip l.tail).map (fun p : Fin n × Fin n => T p.1 p.2)).sum

/-! ## The tour of a spanning tree -/

/-- **The tour of a spanning tree.**  The paper's proof of Theorem 4 uses "a walk
beginning and ending at `i` which traverses each edge of `H` exactly once in each
direction", where `H` is a spanning tree of `G`.  A tree with `n` nodes has `n-1` edges,
so the tour has `2(n-1)` steps. -/
def tourLength (n : ℕ) : ℕ := 2 * (n - 1)

/-- **The length of the tour.**  The tour of a spanning tree of a graph with `n` nodes has
`2(n-1)` steps: each of the `n-1` edges of the tree is traversed once in each
direction. -/
theorem tour_length (n : ℕ) : tourLength n = 2 * (n - 1) := rfl

/-! ## Theorem 4: the cover time is at most `2e(n-1)` -/

/-- **The cover time is bounded by the tour** (the first half of the proof of Theorem 4):
the expected time to cover the graph is at most the expected time to visit the vertices of
the tour of the spanning tree in the order of the tour, which is at most the sum of the
one-way times along the tour. -/
theorem coverTime_le_tour {G : UGraph n} (ET : ExpectedTimes G) (i : Fin n)
    (l : List (Fin n)) (hl : l.length = 2 * (n - 1)) (hl2 : 2 ≤ l.length) :
    ET.cover i ≤ ((l.zip l.tail).map (fun p : Fin n × Fin n => ET.T p.1 p.2)).sum := by
  have h := ET.markov l i hl2
  exact h

/-- **Theorem 4 of the paper** (p. 219): the expected time to cover the graph, from any
start, is at most `2e(n-1)`.

The proof is the paper's: the tour of the spanning tree traverses each of the `n-1` edges
of the tree once in each direction, so the sum of the one-way times along the tour is the
sum of `n-1` round trips; each round trip costs at most `2e` (Lemma 2), and the cover time
is at most the sum of the one-way times (the Markov property).

The two probabilistic inputs of the proof — the Markov property and Lemma 2 — are the
fields `markov` and `round` of `ExpectedTimes`, that is, they are hypotheses here.  **Audit
(22 Oct 2026):** both fields are stronger than the paper's facts and false for real random
walks (`markov` for arbitrary lists, `round` for non-edges), and `ExpectedTimes` is not tied to
`Walk.stepProb`, so this theorem is not a proof of the paper's Theorem 4.  The combinatorial input — that the tour of the spanning tree
traverses each of its `n-1` edges once in each direction — is the hypothesis `hround`
below. -/
theorem coverTime_bound {G : UGraph n} (ET : ExpectedTimes G) (i : Fin n)
    (l : List (Fin n)) (hl : l.length = 2 * (n - 1)) (hl2 : 2 ≤ l.length)
    (hround : ((l.zip l.tail).map (fun p : Fin n × Fin n => ET.T p.1 p.2)).sum
        ≤ (n - 1) * (2 * (ET.e : ℚ))) :
    ET.cover i ≤ 2 * (ET.e : ℚ) * (n - 1) := by
  have h1 := coverTime_le_tour ET i l hl hl2
  linarith

/-- **The memory of the Monte Carlo algorithm.**  The survey records, for this reference,
the memory `O(log n)` of the randomised algorithm: the walk is run for a multiple of
`2m(n-1)` steps, and the counter of the steps needs `⌈log₂ (mn)⌉` bits.  The bound on the
number of steps is the one of Theorem 4; the memory statement is the arithmetic below. -/
theorem monteCarlo_bits {m n : ℕ} (hmn : 1 ≤ m * n) :
    Nat.clog 2 (2 * m * n) ≤ 1 + Nat.clog 2 m + Nat.clog 2 n := by
  have h1 : m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by omega) _
  have h2 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) _
  apply (Nat.clog_le_iff_le_pow (b := 2) (by omega)).2
  rw [show 2 * m * n = 2 * (m * n) by ring,
    show 1 + Nat.clog 2 m + Nat.clog 2 n = (Nat.clog 2 m + Nat.clog 2 n).succ by omega,
    pow_succ]
  have h3 : m * n ≤ (2 ^ Nat.clog 2 m) * (2 ^ Nat.clog 2 n) := by
    exact Nat.mul_le_mul h1 h2
  have h4 : 2 * (m * n) ≤ 2 * ((2 ^ Nat.clog 2 m) * (2 ^ Nat.clog 2 n)) := by
    nlinarith
  have h5 : (2 ^ Nat.clog 2 m) * (2 ^ Nat.clog 2 n) = 2 ^ (Nat.clog 2 m + Nat.clog 2 n) := by
    rw [← pow_add]
  rw [h5] at h4
  have h6 : 2 ^ (Nat.clog 2 m + Nat.clog 2 n) ≤ 2 ^ (1 + Nat.clog 2 m + Nat.clog 2 n) := by
    gcongr
    omega
  linarith

end MobilityMatters.Papers.Aleliunas1979Random
