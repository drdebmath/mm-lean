module

public import MobilityMatters.Papers.GatheringSupport

@[expose] public section

/-!
# Want to Gather? No Need to Chatter! (Bouchard, Dieudonné and Pelc, 2023)

Sébastien Bouchard, Yoann Dieudonné and Andrzej Pelc, *Want to Gather? No Need to
Chatter!*, SIAM Journal on Computing 52(2), 2023 (PODC 2020).  The PDF is
`MobilityMatters/papers/Bouchard2023Chatter.pdf`.

**Known model errors (audit, 22 Oct 2026; `verify/papers-audit.md`).**
* `CountPerception` / `CountAlgo` are defined but **unused**: the round function `agentStep` of
  `GatheringSupport` still uses the label-revealing `Perception` (labels indexed by the agents'
  identities), so the silent model is not what the run executes.  Wake-up is not modelled.
* The four `..._statement` defs were placeholders `def ... : Prop := True`; they have been
  removed, and the paper's results are NOT STATED in Lean.

This file defines the paper's *silent* perception -- an agent knows only how many agents stand
on its node -- and records the paper's results, which are not stated in Lean.

## The model

The paper's model (§1):

* a team of mobile agents starts from different nodes of an unknown network, possibly
  at different times, and has to meet at the same node *and declare that they have all
  met*;
* the agents have different **labels**, which are positive integers;
* the agents move in **synchronous rounds** along the links of the network;
* the paper's contribution is to ask "whether this ability of talking is needed for
  gathering": in the model of this paper, "at any time an agent knows how many agents
  are at the node that it currently occupies but agents do not see the labels of other
  co-located agents and cannot exchange any information with them. They also do not see
  other nodes than the current one".

The model of the labelled agents (the state, the perceptions, the algorithm and the
round) is the one of `MobilityMatters.Papers.GatheringSupport`, which the papers of
the family share; the *silent* model of this paper is the one in which the perception
of an agent carries only the **number** of the co-located agents (`CountPerception`
below; unused by the run, see above).

## The results

* the first algorithm works "under the assumption that agents know a priori some upper
  bound `N` on the size of the network, and it works in time polynomial in `N` and in
  the length `ℓ` of the smallest label" (§1);
* the second algorithm "does not assume any a priori knowledge about the network but
  its complexity is exponential in the size of the network and in the labels of
  agents. Its purpose is to show feasibility of gathering under this harsher scenario";
* as a by-product, the paper solves the **leader election** problem among agents in the
  same weak model, and the **gossiping** problem.

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §1, p. 1: the model: labelled agents, synchronous rounds, and the *silent* perception: only the number of the co-located agents | `CountPerception`, `countPerception`, `CountAlgo` | DEFINED, unused (the run uses the label-revealing `Perception`) |
| §1, p. 1: the gathering with detection: the agents meet at a node and declare it | `GathersWithDetection` (in `GatheringSupport`) | DEFINED |
| §3, p. 1:10, **Theorem 3.1**: the algorithm *GatherKnownUpperBound* solves the gathering problem and the leader election problem in the silent model, in time polynomial in `N` and in `ℓ` | — | NOT STATED (the earlier `True` placeholder was removed; the algorithm has five phases and its proof runs through Lemmas 3.1-3.3; it is not formalised) |
| §4: the second algorithm, which needs no bound on the size of the network and is exponential in the size and in the labels | — | NOT STATED (placeholder removed; the algorithm is not formalised) |
| §1, p. 1: the by-products: leader election and gossiping in the silent model | — | NOT STATED (placeholders removed; the two problems are not families of this survey) |

## Gaps and errors found in the paper

None found.  The paper's result is the one the survey records for the labelled variant
of the family *gathering-graphs*: "Gathering with no communication at all."
-/

namespace MobilityMatters.Papers.Bouchard2023Chatter

open MobilityMatters.Papers.GatheringSupport
open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {ι : Type*}

/-- The **silent perception** of an agent in a round: the degree of the node it stands
on, the port it entered that node by, and the **number** of the agents co-located
with it.

This is the perception of the paper's model: "we only assume that at any time an
agent knows how many agents are at the node that it currently occupies but agents do
not see the labels of other co-located agents and cannot exchange any information with
them" (§1). -/
structure CountPerception (ι : Type*) (D : ℕ) where
  /-- the degree of the node the agent is at -/
  degree : ℕ
  /-- the port through which the agent entered its node -/
  entry : Option (Fin D)
  /-- the number of the agents co-located with the agent -/
  count : ℕ

/-- The **silent perception** of the agent `i` in the state `s`: the degree of its node,
the port it entered it by, and the number of the agents co-located with it. -/
def countPerception (G : Net V D) [DecidableEq V] [Fintype ι] (s : AgentState V ι D) (i : ι) :
    CountPerception ι D :=
  { degree := G.degree (s.pos i)
    entry := s.entry i
    count := (Finset.univ.filter fun j => s.pos j = s.pos i).card }

/-- The **silent algorithm** of the agents: the port the agent leaves by, given the
silent perceptions of its previous rounds (its memory) and its own label. -/
def CountAlgo (ι : Type*) (D : ℕ) := List (CountPerception ι D) → ℕ → Option (Fin D)

/- The paper's results (Theorem 3.1, *GatherKnownUpperBound*; the second algorithm; leader
election and gossiping in the silent model) are NOT formalised.  The earlier `True`
placeholders for them were removed after the audit of 22 Oct 2026. -/

end MobilityMatters.Papers.Bouchard2023Chatter
