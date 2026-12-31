module

public import MobilityMatters.Papers.GatheringSupport

@[expose] public section

/-!
# Fast deterministic gathering with detection on arbitrary graphs: the power of many
# robots (Molla, Mondal and Moses, 2023)

Anisur Rahaman Molla, Kaushik Mondal and William K. Moses Jr., *Fast deterministic
gathering with detection on arbitrary graphs: the power of many robots*, IPDPS 2023,
pp. 47-57.  The PDF is `MobilityMatters/papers/Molla2023Fast.arxiv.pdf`.

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**
* The model (`AgentState`, `Algo`, from `GatheringSupport`) has no face-to-face messages, no
  knowledge of `n`, and no detect or terminate output; it also inherits the label leak of
  `GatheringSupport` (labels indexed by identity).  NOT FAITHFUL.
* `GathersWithDetectionAt` drops detection: it only says the robots are on one node.
* `tradeoff1/2/3_statement` were `True` placeholders; they have been removed (NOT STATED).
No statement of the paper is proved or stated in Lean.

This file gives an (unfaithful) **model** of gathering with detection with many robots, and
records the paper's results in prose.

## The model

The paper's model:

* "gathering of `k` robots, initially arbitrarily placed on the nodes of an `n`-node
  graph, asks that these robots coordinate and communicate in a local manner, as
  opposed to global, to move around the graph, find each other, and settle down on a
  single node as fast as possible";
* "a more difficult problem is **gathering with detection**, where once the robots
  gather, they must subsequently realize that gathering has occurred and then
  terminate";
* the graph is an arbitrary **connected** graph; the robots have **distinct labels**,
  which they know, and the algorithm is **deterministic**;
* the time of the algorithm is the number of rounds until the robots gather *and
  detect* it.

The model of the labelled agents (the state, the perceptions, the algorithm and the
round) is the one of `MobilityMatters.Papers.GatheringSupport`, which the papers of
the family share; the gathering with detection is `GathersWithDetection` (but see the audit note).

## The results

The paper's trade-offs (§1, "We design a deterministic algorithm for gathering with
detection with the following trade-offs depending on how many robots are present"):

* `(i)` when `k ≥ ⌈n/2⌉ + 1`, the algorithm takes `O(n³)` rounds;
* `(ii)` when `k ≥ ⌈n/3⌉ + 1`, the algorithm takes `O(n⁴ log n)` rounds;
* `(iii)` otherwise, the algorithm takes `Õ(n⁵)` rounds;
* the algorithm "is not required to know `k`, but only `n`", and it improves on the
  state of the art `Õ(n⁵ log ℓ)` of [TaShma2014Deterministic] (for the fault-free
  gathering).

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §1, p. 1: the model: `k` labelled robots on an arbitrary connected `n`-node graph, in synchronous rounds, communicating locally | `AgentState`, `Algo` (in `GatheringSupport`) | DEFINED, NOT FAITHFUL (no messages, no knowledge of `n`, no detect/terminate output) |
| §1, p. 1: **gathering with detection**: the robots gather, then realize it and terminate | `GathersWithDetection` (in `GatheringSupport`), `GathersWithDetectionAt` | DEFINED; `GathersWithDetectionAt` drops detection |
| §1, p. 1, the trade-off `(i)`: `k ≥ ⌈n/2⌉ + 1` gives `O(n³)` rounds | — | NOT STATED (the earlier `True` placeholder was removed; the algorithm is not formalised) |
| §1, p. 1, the trade-off `(ii)`: `k ≥ ⌈n/3⌉ + 1` gives `O(n⁴ log n)` rounds | — | NOT STATED (placeholder removed) |
| §1, p. 1, the trade-off `(iii)`: otherwise `Õ(n⁵)` rounds | — | NOT STATED (placeholder removed) |
| §1, p. 1: the algorithm needs to know `n` but not `k` | — | NOT STATED |

## Gaps and errors found in the paper

None found.  The paper's `O(n³)` bound is the one the survey records for the labelled
variant of the family *gathering-graphs* ("`O(n³)`", with the assumptions "more than
`n/2` agents" and "`n` known").
-/

namespace MobilityMatters.Papers.Molla2023Fast

open MobilityMatters.Papers.GatheringSupport
open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {ι : Type*}

/- The paper's three trade-offs (`O(n³)` rounds for `k ≥ ⌈n/2⌉ + 1`, `O(n⁴ log n)` for
`k ≥ ⌈n/3⌉ + 1`, `Õ(n⁵)` otherwise) are NOT formalised.  The earlier `True` placeholders for
them were removed after the audit of 22 Oct 2026. -/

/-- Meant as the **gathering with detection** of the paper, in the fault-free model.
**Audit (22 Oct 2026):** it only says that the robots are all on one node; the declaration
(detection) is dropped. -/
def GathersWithDetectionAt (G : Net V D) [DecidableEq V] (A : Algo ι D)
    (start : AgentState V ι D) (t : ℕ) : Prop :=
  ∃ v, ∀ i,
    (agentRun G A (fun _ => false) (fun _ _ _ _ => none) (fun _ _ => 0) start t).pos i = v

end MobilityMatters.Papers.Molla2023Fast
