# [Datta2013Local] — notes kept from the removed `Papers/Datta2013Local.lean` (12 Nov 2026)

`MobilityMatters/Papers/Datta2013Local.lean` was not imported by the library, no longer compiled
(it predates several engine changes), and no tracker row cited it as a proof; it was removed on
12 Nov 2026 with four other dead files (`Papers/Miller2015Tradeoffs.lean`,
`Papers/Nagahama2022Grid.lean`, `Survey/ObliviousExploration.lean`,
`Theorems/CrashTerminatingPairs.lean`).  Its definitions (the model of §2, the symmetry of the
views) were never used elsewhere.  Its prose — the reading of the paper, the correspondence table
and the gap found in Theorem 2.1 — is kept here verbatim, since three reports cite it.

# Ring exploration with oblivious myopic robots (Datta, Lamani, Larmore and Petit, 2013)

Ajoy K. Datta, Anissa Lamani, Lawrence L. Larmore and Franck Petit, *Ring Exploration with
Oblivious Myopic Robots*, arXiv:1205.5003 (May 2012); the journal version is
*Theoretical Computer Science* 561:47–68 (2014).  The PDF read here is the arXiv version
of May 2012.

This file formalises the paper's **model** (§2) and the technical lemma on which its
negative results rest, the **symmetry of the views**:

* the **model** (§2): an anonymous, unoriented ring of `n` nodes, `k ≤ n` *oblivious*
  robots (no memory, no light), each with a **multiplicity sensor** of visibility `φ`;
  the three computational models (semi-synchronous, synchronous, asynchronous) and the
  definition of a **computation**;
* the **problem** (Definition 2.1): a deterministic exploration protocol;
* the **symmetry lemma** (the technical content of the proof of Theorem 2.1): a
  rotation of the ring carries the views to the views, so the same actions are
  applicable at rotated configurations.

The negative results of §3 (Lemma 3.1 to Lemma 3.10 and Theorem 3.1: *no deterministic
exploration protocol exists in the semi-synchronous model when `φ = 1*) and the
algorithms of §4 (five robots in the synchronous model) are **stated only**: their
proofs are long case analyses on the shape of the `1.block`s and on the rules of the
protocol, and they are not reproduced here.

## The model (§2 of the paper)

* The network is a **ring** of `n` nodes `u_0, ..., u_{n-1}`; it is *anonymous* and
  *unoriented*: no robot can tell whether a node is on the left or on the right of
  another one.
* There are `k ≤ n` **anonymous**, **oblivious** robots (no memory of their past
  actions, no communication).  Several robots may stand on the same node: such a node
  is a **tower**, and the number of robots on a node is its **multiplicity** `M_i`.
* A **configuration** is the sequence `γ = ⟨M_0, ..., M_{n-1}⟩` of the multiplicities.
  It is **towerless** if every multiplicity is at most one, and **terminal** if no
  robot can move.
* A robot standing on `u_i` sees, in its *Look* phase, the sequence of the
  multiplicities of the `2φ + 1` nodes within distance `φ`; the ring being
  unoriented, the sequence is read in one of the two orientations.  The view is
  **symmetric** when the two orientations give the same sequence.
* A robot repeats the **Look–Compute–Move** cycle: it computes a destination (one of
  the two neighbours) and moves there.  The **scheduler** (an omniscient adversary)
  chooses, at every step, a non-empty set of robots to activate; the scheduler is
  **fair** (every robot is activated infinitely often).  The three models are the
  semi-synchronous one (the ATOM model), the fully synchronous one (all the enabled
  robots act) and the asynchronous one.
* A **computation** is an infinite sequence of configurations, each obtained from the
  previous one by a step of the scheduler.

## The proof, in outline

1. **The symmetry of the views.**  A rotation of the ring by `a` nodes carries the
   view of the robot on `u` to the view of the robot on `u + a`, and a reflection
   carries it to the reflected view.  Hence the same actions are applicable at
   rotated configurations, which is the technical step of the proof of Theorem 2.1
   ("the set of actions that led the system from `γ_i` to `γ_{i+1}` are also
   applicable in `γ_l`").  (`view_rotate`, `view_mirror`.)

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| the model of §2, p. 4 (multiplicities, towers, views, computations) | `Multiplicity`, `View`, `view`, `Step`, `Computation` | PROVED (definitions) |
| Definition 2.1, p. 5 (deterministic exploration protocol) | `ExplorationProtocol`, `Explores`, `Terminal` | PROVED (definitions) |
| Theorem 2.1, p. 5 (no two configurations of an execution are undistinguished) | — | STATED ONLY (the proof replays the actions of one configuration at another; the replayed computation is a computation of the protocol, and the contradiction with the termination of the original one requires the formalisation of the replay, which is not done here) |
| Lemmas 3.1–3.10, pp. 6–9 (no exploration protocol in the semi-synchronous model) | — | STATED ONLY (long case analyses on the `1.block`s and on the rules of the protocol) |
| Theorem 3.1, p. 9 (no exploration in the semi-synchronous model, `φ = 1`) | — | STATED ONLY (a corollary of the lemmas above) |
| Theorem 3.2, p. 9 and §4 (five robots in the synchronous model) | — | STATED ONLY (the algorithms and their correctness proof are not reproduced here) |

## Gaps and errors found in the paper

* The proof of Theorem 2.1 replays the actions of `γ_i` at the undistinguished
  configuration `γ_l` and concludes that "there exists an execution `c` of `P` leading
  to the infinite sequence of actions starting for `γ_i`", which "contradicts the
  assumption that `c` terminates in finite time".  The replayed computation is a
  computation of the protocol, but the contradiction is not immediate: the replayed
  computation may well terminate as well.  The theorem is used as a black box in the
  negative results, and the gap is not visible there.
