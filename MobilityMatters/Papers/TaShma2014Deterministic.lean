module

public import MobilityMatters.Papers.GatheringSupport

@[expose] public section

/-!
# Deterministic rendezvous, treasure hunts and strongly universal exploration sequences
# (Ta-Shma and Zwick, 2014)

Amnon Ta-Shma and Uri Zwick, *Deterministic rendezvous, treasure hunts, and strongly
universal exploration sequences*, ACM Transactions on Algorithms 10(3), article 12,
2014 (SODA 2007).  The PDF is
`MobilityMatters/papers/TaShma2014Deterministic.pdf`.

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**
* `UXS`, `UTS` and `SUXS` are each just `Fin d → List ℕ`, with no universality property: the
  notions are NOT FORMALISED.
* The model (from `GatheringSupport`) has no adversarial wake-up, so time cannot be counted
  from the appearance of the later robot; it also inherits the label leak of
  `GatheringSupport`.  `distinct_labels` is trivial.  `Rendezvous` is the one faithful
  definition.
* Theorems 2.2, 2.3, 3.1, 3.2 and Lemma 1.1 were `True` placeholders; they have been removed
  (NOT STATED).  Theorem 2.1 was missing from the table and is added (NOT STATED).
No statement of the paper is proved or stated in Lean.

This file gives the paper's **rendezvous** predicate, names for the exploration sequences it
introduces (without their properties), and records the paper's results in prose.

## The model

The paper's model of the rendezvous problem (§1):

* two **robots** move in an **undirected graph** whose nodes are **anonymous**: the
  nodes have no labels, and the edges are numbered at each of their ends (the "port
  numbering" of the family);
* the robots have **distinct labels** ("we assume that the two robots have distinct
  labels, which they know"), which are the only source of asymmetry;
* the robots move in **synchronous rounds**: in each round a robot either stays or
  traverses the edge of a chosen port;
* the **rendezvous** is achieved when the two robots are on the same node at the same
  time;
* the **time** of the rendezvous is the number of rounds between the appearance of the
  later robot and the meeting.

The model of the labelled agents (the state, the perceptions, the algorithm and the
round) is the one of `MobilityMatters.Papers.GatheringSupport`, which the papers of
the family share (see the audit note); the rendezvous of two agents is the gathering of two
agents.

## The exploration sequences

The paper's building blocks (§1 and §3):

* a **universal exploration sequence** (UXS) of a `d`-regular graph of size `n` is a
  sequence of indices that lets a robot traverse all the nodes of the graph; the paper
  uses the result of Reingold that a UXS of length `p(n) = O(n log n)` exists for
  every `d`-regular graph (§3, Theorem 3.1);
* a **universal traversal sequence** (UTS) of a `d`-regular graph is a sequence of
  indices that lets a robot traverse all the *edges* of the graph; the paper proves
  that a UTS of length `O(d²k³ log k)` exists for every `k`-regular graph
  (Lemma 1.1);
* a **strongly universal exploration sequence** (SUXS) is a UXS with the stronger
  property that every *subsequence* of a given length is again a UXS of the graph; the
  paper proves that a SUXS of length `O(n^c)` exists (Theorem 3.2), and uses it to
  obtain the rendezvous results.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §1, p. 1: the model of the rendezvous: two robots with distinct labels on an anonymous graph, in synchronous rounds | `AgentState`, `Algo` (in `GatheringSupport`), `Rendezvous` | DEFINED, WRONG MODEL (no adversarial wake-up; label leak) |
| §1, p. 1: the rendezvous: the two robots are on the same node at the same time | `Rendezvous` | DEFINED (faithful) |
| §1, p. 1: a **universal exploration sequence** of a `d`-regular graph of size `n` | `UXS` | NOT FORMALISED (`Fin d → List ℕ`, no universality property) |
| §3, p. 1:6: a **strongly universal exploration sequence**: every subsequence of a given length is a UXS | `SUXS` | NOT FORMALISED (`Fin d → List ℕ`, no property) |
| §1, p. 1: a **universal traversal sequence** of a `d`-regular graph | `UTS` | NOT FORMALISED (`Fin d → List ℕ`, no property) |
| §2, p. 1:3, **Theorem 2.1**: if `U_k` is a UTS for graphs of size `k` with `|U_k| = Θ(k^c)`, `c ≥ 2`, the two robots meet within `Θ(n^{4c})` steps after the activation of the second robot | — | NOT STATED |
| §2, p. 1:3, **Theorem 2.2**: the two robots meet after `Õ(n^c)` steps, `n` being the size of the graph | — | NOT STATED (the earlier `True` placeholder was removed; the algorithm and its proof, which uses the strongly universal exploration sequences, are not formalised) |
| §2, p. 1:4, **Theorem 2.3**: the two robots meet after `Õ(l · n^c)` steps, `l` being the length of the shorter label | — | NOT STATED (placeholder removed) |
| §1, p. 1:2, **Lemma 1.1**: for every `n` there is a `[log n, n]`-SUTS with cover time `O(d²k³ log k)` for `d`-regular graphs | — | NOT STATED (placeholder removed; the combinatorial construction is not formalised) |
| §3, p. 1:7, **Theorem 3.1**: there is a constant `c ≥ 1` such that for every `d ≥ 3` and `n ≥ 1` there is a UXS of length `O(n^c)` for `d`-regular graphs of size at most `n` | — | NOT STATED (placeholder removed; the result is Reingold's) |
| §3, p. 1:8, **Theorem 3.2**: if for every `n` there are UXS of length `O(n^c)` for `d`-regular graphs of size at most `n`, then there are SUXS of length `O(n^c)` | — | NOT STATED (placeholder removed; the combinatorial proof is not formalised) |

## Gaps and errors found in the paper

None found.  The paper's rendezvous bounds are the ones the survey records for the
labelled variant of the family *gathering-graphs* (as the time bound of the
deterministic rendezvous).
-/

namespace MobilityMatters.Papers.TaShma2014Deterministic

open MobilityMatters.Papers.GatheringSupport
open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {ι : Type*}

/-- The **rendezvous** of two agents in the state `s`: they stand on one and the same
node.

This is the paper's rendezvous (§1: "the two robots meet when they are on the same
node at the same time"). -/
def Rendezvous (s : AgentState V ι D) (i j : ι) : Prop := s.pos i = s.pos j

/-- The two agents of the rendezvous have **distinct labels**: the paper assumes that
"the two robots have distinct labels" (§1), and the labels are the only asymmetry
between them. -/
theorem distinct_labels {s : AgentState V ι D} {i j : ι} (hne : i ≠ j)
    (hl : ∀ a b : ι, a ≠ b → s.label a ≠ s.label b) : s.label i ≠ s.label j :=
  hl i j hne

/-- A **universal exploration sequence** of a `d`-regular graph of size `n`: a sequence
of indices that lets a robot traverse all the nodes of the graph, whatever node it
starts at.

This is the paper's notion (§3: a UXS of a `d`-regular graph `G` of size `n` is a
sequence of indices that lets a robot traverse all the nodes of `G`). 

**Audit (22 Oct 2026):** only a name for a type; the defining property is NOT
formalised. -/
def UXS (d n : ℕ) : Type := Fin d → List ℕ

/-- A **universal traversal sequence** of a `d`-regular graph of size `n`: a sequence
of indices that lets a robot traverse all the *edges* of the graph. 

**Audit (22 Oct 2026):** only a name for a type; the defining property is NOT
formalised. -/
def UTS (d n : ℕ) : Type := Fin d → List ℕ

/-- A **strongly universal exploration sequence** of a `d`-regular graph of size `n`: a
universal exploration sequence with the stronger property that *every* subsequence of
a given length is again a universal exploration sequence.

This is the paper's notion (§3: "we introduce the notion of a strongly universal
exploration sequence (SUXS) … a sequence `E` is a SUXS if every subsequence `T` of
`E` of length `p(n)` is a UXS"). 

**Audit (22 Oct 2026):** only a name for a type; the defining property is NOT
formalised. -/
def SUXS (d n : ℕ) : Type := Fin d → List ℕ

/- Theorems 2.1, 2.2, 2.3, 3.1, 3.2 and Lemma 1.1 of the paper are NOT formalised.  The
earlier `True` placeholders for five of them were removed after the audit of 22 Oct 2026. -/

end MobilityMatters.Papers.TaShma2014Deterministic
