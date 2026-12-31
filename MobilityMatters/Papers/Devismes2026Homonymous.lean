module

public import MobilityMatters.Papers.GatheringSupport

@[expose] public section

/-!
# Can like attract like? A study of homonymous gathering in networks (Devismes,
# Dieudonné and Labourel, 2026)

Stéphane Devismes, Yoann Dieudonné and Arnaud Labourel, *Can like attract like? A study
of homonymous gathering in networks*, STOC 2026, pp. 933-942 (arXiv:2510.25451).  The
PDF is `MobilityMatters/papers/Devismes2026Homonymous.pdf`.

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**
* The model is the one of `GatheringSupport`, whose `Perception` indexes the reported labels by
  the agents' **global identities**: homonyms can always be told apart, so the model is WRONG
  for homonyms.  It also has a free `stopped`, no wake-up and no exchange.
* `Gatherable` was a placeholder `def Gatherable (L : Team ι) : Prop := True`, and the three
  `..._statement` defs were `True` placeholders; all four have been removed, and the
  definition of gatherability and the paper's results are NOT STATED in Lean.
* `homonyms_same_port` is a one-line re-export of `good_agents_same_port`.
* `Team := List ℕ` should be a multiset (minor).

This file defines a **team** and the **homonyms**, and records the paper's results, which are
not stated in Lean.

## The model

The paper's model (§1):

* a team of mobile agents starts from **distinct** nodes of an undirected graph, has
  to meet at the same node and "simultaneously declare that they all met";
* the agents "execute the same algorithm, which they start when activated by an
  adversary or when an agent enter their initial node";
* the agents move "from node to node by traversing edges of the network in synchronous
  rounds";
* "their perceptions and interactions are always strictly local: they have no
  visibility beyond their current node and can communicate only with agents occupying
  the same node";
* each agent has an integer **label**, known to itself; the labels need **not** be
  pairwise distinct: the agents that share a label are the **homonyms**;
* a **team** `L` is the multiset of the labels of the agents; it is **gatherable** if
  "for every possible initial setting of `L`, there exists an algorithm, even dedicated
  to that setting, that solves gathering".

The model of the labelled agents (the state, the perceptions, the algorithm and the
round) is the one of `MobilityMatters.Papers.GatheringSupport`, which the papers of
the family share.

## The results

* a full **characterisation of the gatherable teams** (§1);
* an algorithm that gathers all of them in `poly(n, log λ)` time, `n` being the order
  of the graph and `λ` the smallest label of the team; it requires the agents to
  initially share only `O(log log log µ)` bits of common knowledge, `µ` being the
  multiplicity index of the team (the largest label multiplicity in `L`);
* this dependency is almost optimal: "no algorithm can gather every gatherable team
  in `poly(n, log λ)` time, with initially `o(log log log µ)` bits of common
  knowledge".

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §1, p. 1: the model: labelled agents in synchronous rounds, strictly local perceptions, homonyms | `AgentState`, `Algo` (in `GatheringSupport`) | DEFINED, WRONG MODEL for homonyms (labels indexed by identity) |
| §1, p. 1: a **team** `L`: the multiset of the labels of the agents | `Team` | DEFINED (as a list, not a multiset) |
| §1, p. 1: a team is **gatherable** if, for every initial setting of `L`, some algorithm gathers it | — | NOT STATED (the earlier `Gatherable := True` placeholder was removed) |
| §1, p. 1: the **homonyms** of a team: the agents that share a label | `homonyms`, `homonyms_same_port` | DEFINED; `homonyms_same_port` PROVED (a re-export of `good_agents_same_port`, in the unfaithful model) |
| §1, p. 1: the characterisation of the gatherable teams | — | NOT STATED (placeholder removed; the characterisation is the main theorem of the paper; it is not formalised) |
| §1, p. 1: the algorithm gathers every gatherable team in `poly(n, log λ)` rounds with `O(log log log µ)` bits of common knowledge | — | NOT STATED (placeholder removed; the algorithm and its proof are not formalised) |
| §1, p. 1: the lower bound: `o(log log log µ)` bits of common knowledge do not suffice for a `poly(n, log λ)`-time algorithm | — | NOT STATED (placeholder removed; the lower bound is not formalised) |

## Gaps and errors found in the paper

None found.  The paper's characterisation is the result the survey records for the
homonymous variant of the family *gathering-graphs*.
-/

namespace MobilityMatters.Papers.Devismes2026Homonymous

open MobilityMatters.Papers.GatheringSupport
open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {ι : Type*}

/-- A **team**: the multiset of the labels of the agents of the team.

The paper's team is "the multiset of its labels" (§1). -/
def Team (ι : Type*) := List ℕ

/-- The **homonyms** of a team: the agents that share a label.

The paper's homonyms are the agents that have the same label; they are the agents the
adversary cannot tell apart (§1). -/
def homonyms (s : AgentState V ι D) (i j : ι) : Prop := s.label i = s.label j

/-- Two agents with the same label and the same memory leave by the same port: the
homonyms are indistinguishable for the algorithm, and this is the symmetry the paper's
characterisation rests on. -/
theorem homonyms_same_port (G : Net V D) (A : Algo ι D) (faulty : ι → Bool)
    (adv : ℕ → AgentState V ι D → (ι → Option (Fin D)) → ι → Option (Fin D))
    (t : ℕ) (s : AgentState V ι D) (i j : ι)
    (hgood : faulty i = false) (hgood' : faulty j = false)
    (hlabel : s.label i = s.label j) (hhist : s.hist i = s.hist j) :
    exitPort G A faulty adv t s i = exitPort G A faulty adv t s j :=
  good_agents_same_port A faulty adv t s i j hgood hgood' hlabel hhist

/- Gatherability ("for every initial setting of the team, some algorithm gathers the agents")
and the paper's results (the characterisation of the gatherable teams, the algorithm, and the
lower bound on common knowledge) are NOT formalised.  The earlier `True` placeholders for them
were removed after the audit of 22 Oct 2026. -/

end MobilityMatters.Papers.Devismes2026Homonymous
