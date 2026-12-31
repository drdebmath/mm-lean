module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_labelled` of the family `exploration`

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

section dynamic_labelled
-- Variant "$T$-interval-connected graphs, labelled nodes".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = 1-interval, node-ids = labelled, termination = stop. -/
def assumptions_dynamic_labelled : Assumptions :=
  [("direction", "undirected"), ("dynamics", "1-interval"), ("node-ids", "labelled"), ("termination", "stop")]

-- **Survey result [Sudo2026Tight]** (role "best"), on the variant "$T$-interval-connected graphs, labelled nodes", under the assumptions direction = undirected, dynamics = 1-interval, node-ids = labelled, termination = stop: - agents, memory -, time O((m-n+1)\\,n + n\\log^2 n).  Conditions the survey records for this result: window $T \\ge \\kappa(\\zeta m + n\\log^2 n)$ for a large enough constant $\\kappa$, where $\\zeta = \\zeta(n,m) = \\frac{\\ln n}{1 + \\ln m - \\ln n}$; $T$, $n$ and $m$ unknown; unbounded memory: the agent keeps a map of the nodes and edges it has seen.  Introductory and current best (Theorem 1, algorithm GreedyExp$_0$; $\\zeta$ is their $\\xi(n,m)$ ($\\epsilon$ in v1)). The agent walks, along edges it has never seen missing, to the nearest visited node that has an unused port whose edge was present at every visit, and crosses that edge. Every $\\kappa(\\zeta m' + n'\\log^2 n')$ moves, with $n'$ and $m'$ computed from the nodes seen and the largest port number seen at each node (the agent is not told degrees), it forgets which edges it saw missing, so that each such period has a spanning tree present throughout. A period that does not end the exploration contains at least $\\kappa(\\zeta m' + n'\\log^2 n')/(2n')$ crossings of unused edges into visited nodes (Lemma 8), and there are at most $m-n+1$ such crossings (Corollary 4).
-- Not stated (hub task 234, ruling of 20 Nov 2026; engine finding GA-static-dynamics): the
-- composed model is a STATIC graph.  `model_dynamic_labelled` is `Compose.compose
-- axes_dynamic_labelled familyGoal true parts_dynamic_labelled`, and
-- Assemble/GraphAgents/Compose.lean never reads the axis `dynamics := .oneInterval` (0 references;
-- readings l. 282-293), so the agent walks a fixed graph and every port is always usable.  The
-- source explores a dynamic graph G_t = (V, E(t)), E(t) ⊆ E, "T-interval-connected if (V, ⋂_{i ∈
-- [t..t+T−1]} E(i)) is connected for all t", the agent crossing only present ports P(ν(t), t)
-- ([Sudo2026Tight] arXiv v2, papers/Sudo2026Tight.arxiv-v2.pdf, Section 1.2 p. 4).  The model has
-- no T and no E(t), and `Model` measures only size, edges, team and degree, so neither the window
-- hypothesis nor a window row can be stated.  `Assemble.DynamicRing` is ring-only (planned hub task
-- 394); the arbitrary-graph dynamic exploration builder (T-interval connectivity, KT0 view of v2
-- without the degree, KT1 option, instances with m ≥ n) is a planned task depending on #234.
-- [Sudo2026Tight] Thm 1 p. 5 (KT0): "there exist a function τ(n, m) = O(ξ(n, m)·m + n log^2 n)
-- and a deterministic algorithm A such that, for any n ≥ 3 and m ∈ [n..C(n,2)], a single agent
-- running A explores any τ(n, m)-interval-connected graph with n nodes and m edges in
-- O((m−n+1)n + n log^2 n) time".  Over the static model the withdrawn obligation said only that
-- some labelled-node agent explores every static graph within that bound, which label-DFS does
-- in at most 2m moves (m ≤ (m−n+1) + (n−1)); the KT0 view of v2 also has no degree (p. 4), while
-- the engine shows the degree and the reverse ports (finding E4).

-- **Survey result [Sudo2026Tight]** (role "other"), on the variant "$T$-interval-connected graphs, labelled nodes", under the assumptions direction = undirected, dynamics = 1-interval, node-ids = labelled, termination = stop: - agents, memory -, time O(\\zeta m + n\\log^2 n).  Conditions the survey records for this result: 1-hop view (KT$_1$); window $T \\ge \\kappa(\\zeta m + n\\log^2 n)$ for a large enough constant $\\kappa$; $T$, $n$ and $m$ unknown; unbounded memory.  Theorem 2, algorithm GreedyExp$_1$: walk to the nearest node seen but not visited, in the map of edges never seen missing. Exploration ends within the window itself, so one spanning tree is present throughout. The distance to the nearest unvisited node grows by at most $2n\\log n$ in total when new nodes are visited (Lemma 4) and by $O(\\zeta m + n\\log^2 n)$ when edges are seen missing, through the bound $|E| \\le \\tfrac12|V|^{1+1/j} + \\tfrac12|V|$ for graphs of girth at least $2j+1$ (Lemmas 5 and 6).
-- Not stated (hub task 234, ruling of 20 Nov 2026; engine finding GA-static-dynamics): the
-- composed model is a STATIC graph.  `model_dynamic_labelled` is `Compose.compose
-- axes_dynamic_labelled familyGoal true parts_dynamic_labelled`, and
-- Assemble/GraphAgents/Compose.lean never reads the axis `dynamics := .oneInterval` (0 references;
-- readings l. 282-293), so the agent walks a fixed graph and every port is always usable.  The
-- source explores a dynamic graph G_t = (V, E(t)), E(t) ⊆ E, "T-interval-connected if (V, ⋂_{i ∈
-- [t..t+T−1]} E(i)) is connected for all t", the agent crossing only present ports P(ν(t), t)
-- ([Sudo2026Tight] arXiv v2, papers/Sudo2026Tight.arxiv-v2.pdf, Section 1.2 p. 4).  The model has
-- no T and no E(t), and `Model` measures only size, edges, team and degree, so neither the window
-- hypothesis nor a window row can be stated.  `Assemble.DynamicRing` is ring-only (planned hub task
-- 394); the arbitrary-graph dynamic exploration builder (T-interval connectivity, KT0 view of v2
-- without the degree, KT1 option, instances with m ≥ n) is a planned task depending on #234.
-- KT1 (engine finding GA-nbr-ids): the row needs the 1-hop view, "the identifiers of all
-- neighbors of ν(t) in G_t together with the corresponding port numbers" (p. 4); the engine shows
-- only the agent's own node label.
-- [Sudo2026Tight] Thm 2 p. 5 (KT1): the same τ(n, m) = O(ξ(n, m)·m + n log^2 n), and A explores
-- any τ(n, m)-interval-connected graph within the window.  The withdrawn obligation was a
-- placeholder (`Claim M` with every bound finite; the bound O(ζm + n log^2 n) was not read, and ζ
-- is not a model quantity).

-- **Survey lower bound [Sudo2026Tight]** on the measure `time`: at least \\Omega((m-n+1)\\,n).  Bottleneck: adversarial edge changes.  Theorem 4: each trap edge costs a walk of $\\Omega(n)$ moves back to $V_R$ before $v_n$ is reached.
-- Not stated (hub task 234, ruling of 20 Nov 2026; engine finding GA-static-dynamics): the
-- composed model is a STATIC graph.  `model_dynamic_labelled` is `Compose.compose
-- axes_dynamic_labelled familyGoal true parts_dynamic_labelled`, and
-- Assemble/GraphAgents/Compose.lean never reads the axis `dynamics := .oneInterval` (0 references;
-- readings l. 282-293), so the agent walks a fixed graph and every port is always usable.  The
-- source explores a dynamic graph G_t = (V, E(t)), E(t) ⊆ E, "T-interval-connected if (V, ⋂_{i ∈
-- [t..t+T−1]} E(i)) is connected for all t", the agent crossing only present ports P(ν(t), t)
-- ([Sudo2026Tight] arXiv v2, papers/Sudo2026Tight.arxiv-v2.pdf, Section 1.2 p. 4).  The model has
-- no T and no E(t), and `Model` measures only size, edges, team and degree, so neither the window
-- hypothesis nor a window row can be stated.  `Assemble.DynamicRing` is ring-only (planned hub task
-- 394); the arbitrary-graph dynamic exploration builder (T-interval connectivity, KT0 view of v2
-- without the degree, KT1 option, instances with m ≥ n) is a planned task depending on #234.
-- Instances and shape (DL-M3): the source assumes m ≥ n (Note 1 p. 5: "if m = n − 1, every edge
-- must be present at all times ... the problem reduces to the static case"; Thms 4-5 for every m
-- ∈ [n..C(n,2)]), while the model admits every connected labelled graph, trees included.
-- `NeedsOmegaTime` (Framework/Omega.lean l. 52-55) asks only for SOME admitted instances of
-- every size, so the withdrawn row held for static, sparse reasons (on paths m = n − 1) and
-- dropped the source's per-m quantifier; a faithful restatement needs a per-m shape (e.g.
-- `NeedsOmegaTimeEachOn` with P := edges = m, m ≥ n) over the dynamic builder.
-- [Sudo2026Tight] Thm 4 p. 6: "For every deterministic algorithm A in the KT0 model, every
-- sufficiently large n, and every m ∈ [n..C(n,2)], there exist an ∞-interval-connected graph with
-- n nodes and m edges and a starting node such that a single agent running A from that node
-- requires Ω((m − n + 1)n) time to explore the graph" (proof pp. 17-18: a path with trap edges
-- between V_L and V_R, removed by the adversary).  The withdrawn row was
-- `NeedsOmegaTime M (fun w => ((M.edges w - M.size w) + 1) * M.size w)`; on paths f = n (natural
-- subtraction), at most time + 1 for every solver.

-- **Survey lower bound [Sudo2026Tight]** on the measure `time`: at least \\text{impossible}.  Bottleneck: adversarial edge changes.  With the algorithms below, the smallest window is $\\Theta(m)$ when $m = n^{1+\\Omega(1)}$, and $\\Theta(n^2)$ as a function of $n$ alone (Corollary 2), with or without 1-hop view.
-- The precondition: window $T \\le \\kappa m$ for a small enough constant $\\kappa > 0$ (Theorem 3): for every $n$ large enough and every $m$ with $n \\le m \\le \\binom n2$, some $T$-interval-connected graph with $n$ nodes and $m$ edges has a node that the agent never visits.
-- The precondition: deterministic agent; holds with 1-hop view and even for perpetual exploration.
-- The precondition: for $m \\ge 2n$: two copies of $K_g$ minus one edge, $g = \\lfloor\\sqrt{m/8}\\rfloor$, joined through three nodes and one edge, with a path attached; an agent that enters a copy can be kept inside it for $\\Omega(g^2)$ rounds without disconnecting any window (Lemma 9, which holds even if the agent knows the underlying graph with its ports).
-- The precondition: for $n \\le m < 2n$: a ring whose two edges at one node are removed alternately, which keeps the graph $(n-3)$-interval connected.
-- The survey records this bound as *impossible*, under preconditions
-- the model cannot state (they restrict the claim to a sub-family or
-- a sub-case), so no proposition is stated for it; the survey's own
-- words are in the text above.

-- **Survey lower bound [Sudo2026Tight]** on the measure `time`: at least \\Omega(m).  Bottleneck: adversarial edge changes.  Theorem 5. It bounds the time of the 1-hop-view algorithm below; the first bound is the one for this setting.
-- Not stated (hub task 234, ruling of 20 Nov 2026; engine finding GA-static-dynamics): the
-- composed model is a STATIC graph.  `model_dynamic_labelled` is `Compose.compose
-- axes_dynamic_labelled familyGoal true parts_dynamic_labelled`, and
-- Assemble/GraphAgents/Compose.lean never reads the axis `dynamics := .oneInterval` (0 references;
-- readings l. 282-293), so the agent walks a fixed graph and every port is always usable.  The
-- source explores a dynamic graph G_t = (V, E(t)), E(t) ⊆ E, "T-interval-connected if (V, ⋂_{i ∈
-- [t..t+T−1]} E(i)) is connected for all t", the agent crossing only present ports P(ν(t), t)
-- ([Sudo2026Tight] arXiv v2, papers/Sudo2026Tight.arxiv-v2.pdf, Section 1.2 p. 4).  The model has
-- no T and no E(t), and `Model` measures only size, edges, team and degree, so neither the window
-- hypothesis nor a window row can be stated.  `Assemble.DynamicRing` is ring-only (planned hub task
-- 394); the arbitrary-graph dynamic exploration builder (T-interval connectivity, KT0 view of v2
-- without the degree, KT1 option, instances with m ≥ n) is a planned task depending on #234.
-- KT1 (engine finding GA-nbr-ids): the row needs the 1-hop view, "the identifiers of all
-- neighbors of ν(t) in G_t together with the corresponding port numbers" (p. 4); the engine shows
-- only the agent's own node label.
-- Instances and shape (DL-M3): the source assumes m ≥ n (Note 1 p. 5: "if m = n − 1, every edge
-- must be present at all times ... the problem reduces to the static case"; Thms 4-5 for every m
-- ∈ [n..C(n,2)]), while the model admits every connected labelled graph, trees included.
-- `NeedsOmegaTime` (Framework/Omega.lean l. 52-55) asks only for SOME admitted instances of
-- every size, so the withdrawn row held for static, sparse reasons (on paths m = n − 1) and
-- dropped the source's per-m quantifier; a faithful restatement needs a per-m shape (e.g.
-- `NeedsOmegaTimeEachOn` with P := edges = m, m ≥ n) over the dynamic builder.
-- [Sudo2026Tight] Thm 5 p. 6: "For every deterministic algorithm A in the KT1 model, every
-- sufficiently large n, and every m ∈ [n..C(n,2)], there exist an ∞-interval-connected graph with
-- n nodes and m edges and a starting node such that a single agent running A from that node
-- requires Ω(m) time" (proof p. 17).  The withdrawn row was `NeedsOmegaTime M (fun w => M.edges
-- w)`, true on paths (m = n − 1 ≤ time + 1).  A KT1 lower bound also holds for the poorer KT0
-- view, where it is weaker than Thm 4: (m−n+1)n − m = (m−n)(n−1) ≥ 0.

-- **Survey optimality**: the measure `memory` of the variant "$T$-interval-connected graphs, labelled nodes" is unknown.  Memory is not bounded: the agent keeps a map.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "$T$-interval-connected graphs, labelled nodes" is near.  $O((m-n+1)\\,n + n\\log^2 n)$ against $\\Omega((m-n+1)\\,n)$: tight when $m - n + 1 = \\Omega(\\log^2 n)$, and $\\Theta(n^3)$ as a function of $n$ alone. With 1-hop view, $O(\\zeta m + n\\log^2 n)$ against $\\Omega(m)$: at most a $\\log^2 n$ factor, and $\\Theta(n^2)$ in $n$ alone. The window needed is between $\\Omega(m)$ and $O(\\zeta m + n\\log^2 n)$ for both views.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the gap on the window, $\\Omega(m)$ against $O(\\zeta m + n\\log^2 n)$; it is at most a $\\log^2 n$ factor and remains when $m = n^{1+o(1)}$ [Sudo2026Tight].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: How much smaller can the window be, and how much faster the exploration, for a randomized agent [Sudo2026Tight]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Close the polylogarithmic gap on the time with 1-hop view, $\\Omega(m)$ against $O(\\zeta m + n\\log^2 n)$, and determine exactly what the 1-hop view buys [Sudo2026Tight].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end dynamic_labelled

end exploration

end Claims
