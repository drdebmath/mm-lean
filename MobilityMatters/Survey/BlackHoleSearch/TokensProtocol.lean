module

public import MobilityMatters.Survey.BlackHoleSearch.Models.Tokens

@[expose] public section

/-!
# Dobrev et al. 2013: source-to-model audit

This is an audit, not a protocol or correctness proof. The paper is Dobrev,
Flocchini, Královič and Santoro, *Exploring an unknown dangerous graph using
 tokens*, TCS 472 (2013), pp. 28–45. Page numbers below are printed pages.

* Graph and agents: §2 pp. 30–31 assumes a simple undirected 2-connected
  anonymous graph, locally numbered ports, common safe home, known N and exact
  maximum degree Δ, and Δ+1 anonymous agents following the same algorithm with
  one token each. `GraphInst`, `PortGraph`, `SolvesAt` and `KnownAlgo.P` capture
  much of the graph and common home; `KnownAlgo.P n D` receives the port bound D,
  not necessarily the exact maximum `maxDegree`, and `KnownAlgo.k` is fixed
  across the worlds for one algorithm. `Protocol.init` receives an agent index,
  so anonymity and one initial token are not enforced. In particular D is a
  bound, and admitted graphs need not have D = maximum degree.
* Tokens: §2 p. 31 allows examining center and each incident port atomically,
  then placing or removing at most one token. §3.1–3.2 pp. 32–33 uses a port
  token to mark a dangerous edge, later removes it, and uses center tokens for
  coordination. `tokenize`, `tokenCount`, `tokenCarry`, `View.board` and
  `actStep` instead expose and change a single natural-number count per node;
  carrying, dropping and retrieving counts are represented, with initial count
  zero and carried supply τ, but there is no independent port position or
  port-by-port observation. The count operation can move more than one token in
  one step; τ is not constrained to one. A center token and any port token at
  the same node are observationally indistinguishable in this interface.
  Required repair: explicitly represent center and each incident port as
  separate token locations, carried supply and indistinguishable tokens, with
  atomic local observation and at-most-one legal placement/removal; prove the
  paper's invariants and connect the revised engine to the generated row. No
  encoding or impossibility theorem is asserted here.
* Scheduler: §2 p. 31 allows an unfair scheduler, requires finite link traversal
  and finite wakeup when enabled, and FIFO for agents traversing a directed
  link. `step`, `run`, `Fair` and `SolvesCover` use interleaved atomic node
  actions and arrivals with each agent selected infinitely often, but impose no
  FIFO constraint. A waiting agent may repeatedly take `Action.wait`; there is
  no enabled waiting predicate or explicit wakeup. Fairness is a restriction
  relative to the paper's stated unfair scheduler; lack of FIFO admits additional
  executions. A refinement must address both, not silently identify them.
* Black hole: §2 p. 31 destroys arriving agents without observable trace.
  `arriveStep` changes their status to dead without changing the board. Their
  carried token is encoded in their now-inaccessible state: it is not deposited
  at the node. `Faults.none` concerns additional team faults; it does not remove
  black-hole destruction.
* Output and termination: §2 p. 31 requires at least one survivor, all survivors
  terminate with a map identifying home, current node and black hole, with at
  most Δ − deg(Bh) incorrectly labelled links; §3.1 p. 32 describes the local
  map and suspension/wakeup. `SolvesCover` requires some survivor and all alive
  agents stopped with a port walk from their stopping node covering exactly all
  safe nodes (`CoversSafe`); this identifies the missing node, but does not
  itself state the paper's map or its edge-error bound. A map-to-walk bridge
  and converse/adequacy analysis are not supplied here.
* Exact generated row: `Claims.black_hole_search.obligation_Dobrev2013Tokens_tokens_0`
  universally quantifies d with a world of maximum degree ≤ d, then an algorithm
  with team ≤ d+1 and an admitted witness, solving every admitted world of
  maximum degree ≤ d. `axes_tokens`, `model_tokens`, `Admitted`, `SolvesAt` and
  `coverGoal` select initial black hole, arbitrary graph, async, tokenized
  `SolvesCover`, all instances admitted, and every black-hole location outside
  home and every fair schedule. The row does not assert polynomial moves or the
  paper's memory bound, and allows a class bound d exceeding actual Δ. It does
  not constrain τ = 1 or anonymous initial states. Paper's Δ+1 result is §1.2
  p. 30, not the Δ+2 of the different Balamohan row. A bridge from paper's
  protocol to this quantified obligation is NOT STATED.

Status: protocol, correctness, complexity and generated row STATED ONLY; this
module proves only the following local facts about the existing count interface.
Coordinator semantic review and any model repair precede implementation.
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensAudit

open MobilityMatters.Assemble.BlackHole

/-- A carried token can be dropped on an empty node. -/
theorem drop_one : tokenCount 0 1 1 = 1 ∧ tokenCarry 0 1 1 = 0 := by
  decide

/-- A token on a node can be picked up. -/
theorem retrieve_one : tokenCount 1 0 0 = 0 ∧ tokenCarry 1 0 0 = 1 := by
  decide

/-- The current count interface permits two tokens to be dropped in one action. -/
theorem drop_two_permitted : tokenCount 0 2 2 = 2 ∧ tokenCarry 0 2 2 = 0 := by
  decide

end MobilityMatters.Survey.BlackHoleSearch.TokensAudit
