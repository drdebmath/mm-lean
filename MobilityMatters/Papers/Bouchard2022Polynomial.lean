module

public import MobilityMatters.Papers.GatheringSupport

@[expose] public section

/-!
# Byzantine gathering in polynomial time (Bouchard, Dieudonné and Lamani, 2022)

Sébastien Bouchard, Yoann Dieudonné and Anissa Lamani, *Byzantine gathering in
polynomial time*, Distributed Computing 35(3), 2022 (ICALP 2018, arXiv:1801.07656).
The PDF is `MobilityMatters/papers/Bouchard2022Polynomial.pdf`.

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**
* The model is the one of `GatheringSupport`, which is not faithful (labels indexed by the
  agents' identities, free `stopped`, no wake-up, no exchange, no bound `≤ f`).
* `StronglyByzantine` lives in `Papers.Dieudonne2014Mischief`, which this file does not import.
* An earlier version defined the team size as `f² + f + 1`; the paper (p. 2) says
  `5f² + 6f + 2`.  This is corrected below.
* The earlier `polynomial_statement` was a placeholder `def ... : Prop := True`; it has been
  removed, and the paper's result is NOT STATED in Lean.

This file records the paper's **model** of Byzantine gathering (by reference to the shared
model) and the paper's result, which is not stated in Lean.

## The model

The model is the one of [Dieudonne2014Mischief] and [Bouchard2016Byzantine]:

* an undirected connected network whose edges are numbered at each of their ends;
* the agents carry **distinct positive integer labels**, which they know and which they
  show to the agents they meet;
* the rounds are synchronous; the agents at the same node in the same round exchange
  all the information they have;
* up to `f` agents are **Byzantine**: they may choose an arbitrary port, convey
  arbitrary information, and **change their label in every round** (the paper works in
  the *strong* Byzantine model);
* the task is `f`-**Byzantine gathering with termination**: all the good agents must
  end on one node, in the same round, and declare termination and stop.

The model of the agents (the state, the perceptions, the algorithm and the round) is
the one of `MobilityMatters.Papers.GatheringSupport`, which the papers of the family
share.

## The result

The paper gives "the first polynomial-time Byzantine gathering algorithm": for a team
of good agents whose size is at least quadratic in `f`, the good agents gather in
`poly(n, log λ)` rounds, `n` being the size of the network and `λ` the smallest
label of a good agent; the algorithm needs `O(log log log n)` bits of global
knowledge.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §1, p. 1: the model: labelled agents, synchronous rounds, `f` strongly Byzantine agents, gathering with termination | `AgentState`, `Algo` (in `GatheringSupport`), `StronglyByzantine` (in `Papers.Dieudonne2014Mischief`, not imported here) | DEFINED elsewhere (not imported); WRONG MODEL (see above) |
| §1, p. 1: the task: all the good agents gather in the same node in the same round, declare termination and stop | `GoodGathersWithTermination` (in `GatheringSupport`) | DEFINED elsewhere; WRONG MODEL (`stopped` is free) |
| §1, p. 1: the **first polynomial-time Byzantine gathering** algorithm: the good agents gather in `poly(n, log λ)` rounds | — | NOT STATED (the earlier `True` placeholder was removed; the algorithm and its correctness proof are not formalised) |
| §1, p. 1–2: the team size: at least `5f² + 6f + 2` good agents | `teamSize` | DEFINED (the constant only; `teamSize_ge : f ≤ teamSize f` does not express "quadratic"); the theorem is NOT STATED |
| §1, p. 1: the global knowledge: `O(log log log n)` bits | — | NOT STATED (as above) |

## Gaps and errors found in the paper

None found.  The paper's result is the one the survey records for the Byzantine
variant of the family *gathering-graphs*: "First polynomial-time Byzantine gathering",
with the assumptions "good agents at least quadratic in `f`" and "`O(log log log n)`
bits of global knowledge".
-/

namespace MobilityMatters.Papers.Bouchard2022Polynomial

open MobilityMatters.Papers.GatheringSupport
open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {ι : Type*}

/- The paper's main result (the **first polynomial-time Byzantine gathering** algorithm: for a
team of at least `5f² + 6f + 2` good agents, the good agents gather, with termination, in
`poly(n, log λ)` rounds, with `O(log log log n)` bits of global knowledge) is NOT formalised.
An earlier `True` placeholder for it was removed after the audit of 22 Oct 2026. -/

/-- The **team** of good agents needed by the algorithm of the paper: at least
`5f² + 6f + 2` agents (paper, p. 2).  (Corrected after the audit of 22 Oct 2026; an earlier
version said `f² + f + 1`.) -/
def teamSize (f : ℕ) : ℕ := 5 * f * f + 6 * f + 2

/-- The team size is at least `f`.  (This is not the statement that it is quadratic.) -/
theorem teamSize_ge (f : ℕ) : f ≤ teamSize f := by
  unfold teamSize
  omega

end MobilityMatters.Papers.Bouchard2022Polynomial
