module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `directed_labelled` of the family `exploration`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Exploration.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace exploration
-- The survey's problem `exploration`: Graph exploration by a single agent
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section directed_labelled
-- Variant "Directed graphs with labelled nodes".

/-- The variant's assumptions, as the survey records them: direction = directed, dynamics = static, node-ids = labelled, termination = stop. -/
def assumptions_directed_labelled : Assumptions :=
  [("direction", "directed"), ("dynamics", "static"), ("node-ids", "labelled"), ("termination", "stop")]

-- **Survey result [Deng1999Exploring]** (role "introductory"), on the variant "Directed graphs with labelled nodes", under the assumptions direction = directed, dynamics = static, node-ids = labelled, termination = stop: - agents, memory -, time \\phi^{O(\\phi)}\\,m.  Conditions the survey records for this result: unbounded memory.  Theorem 3: no arc is traversed more than $2^{O(\\phi\\log\\phi)}$ times, without knowing $\\phi$. Eulerian digraphs ($\\phi=0$): ratio 2 to the optimal tour, which is optimal; deficiency one: no arc traversed more than four times (Theorem 2).
-- Not stated (hub task 233, ruling of 20 Nov 2026; engine finding GA-bidirected): the composed
-- graph-agent engine has only bidirected port graphs.  `GraphAgentInstance.compat` reads the port
-- graph as a SimpleGraph (Assemble/GraphAgents/Core.lean l. 1020-1026), every port has a reverse,
-- `rev_spec : nbr (nbr v p) (rev v p) = v` (Graphs/AgentsRound.lean l. 113-117), and the view
-- gives it (`arrival := G.rev ..`, finding E4); DirectedCore.lean l. 5-8 records the same reading.
-- So every admitted instance is Eulerian (deficiency 0) and the agent may walk any arc backwards,
-- while the sources explore strongly connected digraphs, traversing arcs "only from tail to head"
-- ([Fleischer2005Exploring] p. 12; [Deng1999Exploring] p. 266; [Albers2000Exploring] p. 1164).
-- Over this model the obligation is an undirected fact (label-DFS solves every instance).  The model
-- has no deficiency measure either (Compose.lean l. 103-106).  Restated after a directed exploration
-- builder on DirectedCore.DiGraph with a deficiency measure (planned hub task 393).
-- [Deng1999Exploring] Thm 3 p. 295: "A graph of deficiency d can be searched so that none of its
-- edges is traversed more than 2^{O(d log d)} times"; Eulerian ratio 2 (p. 267); Thm 2 p. 274.

-- **Survey result [Albers2000Exploring]** (role "other"), on the variant "Directed graphs with labelled nodes", under the assumptions direction = directed, dynamics = static, node-ids = labelled, termination = stop: - agents, memory -, time \\phi^{O(\\log\\phi)}\\,m.  Conditions the survey records for this result: unbounded memory.  First subexponential algorithm; the authors also show that their algorithm needs $\\phi^{\\Omega(\\log\\phi)}m$ on some graphs, and that Greedy, Depth-First and Breadth-First need $2^{\\Omega(\\phi)}m$.
-- Not stated (hub task 233, ruling of 20 Nov 2026; engine finding GA-bidirected): the composed
-- graph-agent engine has only bidirected port graphs.  `GraphAgentInstance.compat` reads the port
-- graph as a SimpleGraph (Assemble/GraphAgents/Core.lean l. 1020-1026), every port has a reverse,
-- `rev_spec : nbr (nbr v p) (rev v p) = v` (Graphs/AgentsRound.lean l. 113-117), and the view
-- gives it (`arrival := G.rev ..`, finding E4); DirectedCore.lean l. 5-8 records the same reading.
-- So every admitted instance is Eulerian (deficiency 0) and the agent may walk any arc backwards,
-- while the sources explore strongly connected digraphs, traversing arcs "only from tail to head"
-- ([Fleischer2005Exploring] p. 12; [Deng1999Exploring] p. 266; [Albers2000Exploring] p. 1164).
-- Over this model the obligation is an undirected fact (label-DFS solves every instance).  The model
-- has no deficiency measure either (Compose.lean l. 103-106).  Restated after a directed exploration
-- builder on DirectedCore.DiGraph with a deficiency measure (planned hub task 393).
-- [Albers2000Exploring] Thm 4 p. 1184: each edge is traversed at most (d+1)^7 d^{2 log d} times
-- (abstract p. 1164: d^{O(log d)} m); Thm 5 p. 1185, Thm 1 p. 1167.

-- **Survey result [Fleischer2005Exploring]** (role "best"), on the variant "Directed graphs with labelled nodes", under the assumptions direction = directed, dynamics = static, node-ids = labelled, termination = stop: - agents, memory -, time O(\\phi^8 m).  Conditions the survey records for this result: unbounded memory.  First algorithm polynomial in $\\phi$; the paper itself was not read, the bound is from the authors' abstract.
-- Not stated (hub task 233, ruling of 20 Nov 2026; engine finding GA-bidirected): the composed
-- graph-agent engine has only bidirected port graphs.  `GraphAgentInstance.compat` reads the port
-- graph as a SimpleGraph (Assemble/GraphAgents/Core.lean l. 1020-1026), every port has a reverse,
-- `rev_spec : nbr (nbr v p) (rev v p) = v` (Graphs/AgentsRound.lean l. 113-117), and the view
-- gives it (`arrival := G.rev ..`, finding E4); DirectedCore.lean l. 5-8 records the same reading.
-- So every admitted instance is Eulerian (deficiency 0) and the agent may walk any arc backwards,
-- while the sources explore strongly connected digraphs, traversing arcs "only from tail to head"
-- ([Fleischer2005Exploring] p. 12; [Deng1999Exploring] p. 266; [Albers2000Exploring] p. 1164).
-- Over this model the obligation is an undirected fact (label-DFS solves every instance).  The model
-- has no deficiency measure either (Compose.lean l. 103-106).  Restated after a directed exploration
-- builder on DirectedCore.DiGraph with a deficiency measure (planned hub task 393).
-- [Fleischer2005Exploring] Thm 1 p. 21: "Our algorithm is O(d^8)-competitive"; p. 13: at most
-- O(d^8 m) edge traversals (the full paper is papers/Fleischer2005Exploring.pdf).

-- **Survey lower bound [Deng1999Exploring]** on the measure `time`: at least \\Omega(\\phi^2 m).  Bottleneck: unbalanced arcs.  Deng and Papadimitriou's own bound (Theorem 1) is about $\\phi^2 m/(2\\log\\phi)$; against randomized strategies they show a ratio of $\\Omega(\\phi/\\log\\phi)$ to the optimal tour (Corollary 2).
-- The precondition: deficiency $\\phi$: the number of arcs to add to make the digraph Eulerian.
-- The precondition: deterministic strategies; the argument does not apply to randomized ones.
-- The precondition: due to Koutsoupias: Corollary 3 of [Deng1999Exploring] gives at least $\\phi^2/4$ times the number of arcs.
-- The bound \\Omega(\\phi^2 m) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

-- **Survey optimality**: the measure `memory` of the variant "Directed graphs with labelled nodes" is unknown.  Memory is not bounded in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Directed graphs with labelled nodes" is gap.  $O(\\phi^8m)$ versus $\\Omega(\\phi^2m)$: factor $\\phi^6$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close $\\Omega(\\phi^2m)$ versus $O(\\phi^8m)$ for online exploration of digraphs with deficiency $\\phi$.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end directed_labelled

end exploration

end Claims
