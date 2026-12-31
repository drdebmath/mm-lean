module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `temporal_offline` of the family `exploration`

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

section temporal_offline
-- Variant "Temporal graphs, schedule known".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = 1-interval, knowledge = map, termination = perpetual. -/
def assumptions_temporal_offline : Assumptions :=
  [("direction", "undirected"), ("dynamics", "1-interval"), ("knowledge", "map"), ("termination", "perpetual")]

-- **Survey result [Erlebach2021Temporal]** (role "best"), on the variant "Temporal graphs, schedule known", under the assumptions direction = undirected, dynamics = 1-interval, knowledge = map, termination = perpetual: - agents, memory -, time O(n^2).  The $n^2$ upper bound is attributed by the authors to Michail and Spirakis. They also give $O(n^{1.5}\\mathrm{tw}^{1.5}\\log n)$ for treewidth $\\mathrm{tw}$, $O(n^{1.8}\\log n)$ for planar and $2n-2$ for cycles, and show inapproximability within $O(n^{1-\\varepsilon})$.
-- Not stated (hub task 238, ruling of 22 Nov 2026): the variant has no model.  temporal-offline
-- records knowledge = map, which the graph-agent engine does not implement (Survey/Exploration/Models.lean
-- l. 61, l. 87-89; defect item 38), and the engine is static (engine finding GA-static-dynamics).  The
-- source algorithm is a centralised offline walk over a known snapshot schedule ([Erlebach2021Temporal]
-- p. 2: "we always assume that we know the graphs of all time steps in advance").  Restated after the
-- standalone offline temporal-exploration model (coordinator follow-up of hub task 238).
-- [Erlebach2021Temporal] p. 2: Michail and Spirakis "show that, under this connectedness assumption,
-- every temporal graph with n vertices can be explored with an arrival time of at most n^2"; p. 3:
-- O(n^1.5 k^1.5 log n) for treewidth k, O(n^1.8 log n) planar, O(n^{1-eps})-inapproximability;
-- Thm 4.7 p. 20: "Every temporal cycle C of length n can be explored in at most 2n - 2 time steps".

-- **Survey result [Kammer2026Weisfeiler]** (role "other"), on the variant "Temporal graphs, schedule known", under the assumptions direction = undirected, dynamics = 1-interval, knowledge = map, termination = perpetual: - agents, memory -, time O(\\sigma n\\log^3 n).  Parameterized by $\\sigma$, the number of classes of the 2-dimensional Weisfeiler–Leman colouring of the temporal graph (their $q$), $1 \\le \\sigma \\le n$; vertex-transitive and distance-regular underlying graphs have $\\sigma = 1$. The walk is computed deterministically in polynomial time, for a long enough lifetime (Theorem 1.1). Some instances need $\\Omega(n\\log n)$ steps for constant $\\sigma$ and $\\Omega(\\sigma n)$ for every $\\sigma$ (Theorem 1.3), so the bound is tight up to polylogarithmic factors. It improves an earlier bound in the number of automorphism orbits (at least $\\sigma$), which needed superpolynomial computation, as reported by [Kammer2026Weisfeiler].
-- Not stated (hub task 238, ruling of 22 Nov 2026): the variant has no model.  temporal-offline
-- records knowledge = map, which the graph-agent engine does not implement (Survey/Exploration/Models.lean
-- l. 61, l. 87-89; defect item 38), and the engine is static (engine finding GA-static-dynamics).  The
-- source algorithm is a centralised offline walk over a known snapshot schedule ([Erlebach2021Temporal]
-- p. 2: "we always assume that we know the graphs of all time steps in advance").  Restated after the
-- standalone offline temporal-exploration model (coordinator follow-up of hub task 238).
-- [Kammer2026Weisfeiler] abstract p. 1: "explored in O(qn log^3 n) time steps, where q is the number
-- of vertex color classes induced by the 2-WL coloring".  The withdrawn row was `Claim` with every
-- bound finite: sigma is not a `Model` measure, so it said only that some algorithm solves.

-- **Survey result [Lahtin2026Exploration]** (role "other"), on the variant "Temporal graphs, schedule known", under the assumptions direction = undirected, dynamics = 1-interval, knowledge = map, termination = perpetual: - agents, memory -, time O(\\mu n\\log\\mu).  Conditions the survey records for this result: at most $\\mu \\ge 2$ edges of the underlying graph missing in each snapshot.  Corollary 1.3 (arXiv v1; their $k$ is $\\mu$ here), for always-connected temporal graphs with enough snapshots, from any start node. It suffices that at most $\\mu$ edges of one fixed spanning tree of the underlying graph are missing in each snapshot (Theorem 1.1). The schedule is computed by a Las Vegas algorithm in expected polynomial time, and deterministically in polynomial time when $\\mu$ is constant (Theorem 1.2). It improves the $O(\\mu n\\log n)$ of Erlebach and Spooner and is within a factor $\\mu$ of their $\\Omega(n\\log\\mu)$ lower bound, both as reported by [Lahtin2026Exploration]; for constant $\\mu$ exploration takes $\\Theta(n)$ steps.
-- Not stated (hub task 238, ruling of 22 Nov 2026): the variant has no model.  temporal-offline
-- records knowledge = map, which the graph-agent engine does not implement (Survey/Exploration/Models.lean
-- l. 61, l. 87-89; defect item 38), and the engine is static (engine finding GA-static-dynamics).  The
-- source algorithm is a centralised offline walk over a known snapshot schedule ([Erlebach2021Temporal]
-- p. 2: "we always assume that we know the graphs of all time steps in advance").  Restated after the
-- standalone offline temporal-exploration model (coordinator follow-up of hub task 238).
-- [Lahtin2026Exploration] p. 1: "each snapshot is connected and differs from a fixed underlying
-- n-vertex graph by at most k edges", "O(nk log k)".  The withdrawn row was `Claim` with every bound
-- finite (no mu measure).

-- **Survey result [Adamson2026Exploration]** (role "other"), on the variant "Temporal graphs, schedule known", under the assumptions direction = undirected, dynamics = 1-interval, knowledge = map, termination = perpetual: - agents, memory -, time O(n^{4/3}\\,\\mathrm{tw}^{9/2}\\log^{5/2} n).  Conditions the survey records for this result: underlying graph of treewidth $\\mathrm{tw}$.  Theorem 2 of the full version (arXiv v2). The underlying graph is divided into parts with few boundary nodes; each part is explored by a team of agents (Theorem 1, on always $S$-connected temporal graphs, in which every snapshot joins every node to some node of a fixed set $S$), and the team schedule is turned into one for a single agent. For small $\\mathrm{tw}$ it is below the $O(n^{3/2}\\sqrt{\\mathrm{tw}\\log n})$ of [Bastide2025Improved]. [Carnevale2026Hiding] cites $\\mathrm{tw}^{11/2}$ for the brief announcement, which was not read.
-- Not stated (hub task 238, ruling of 22 Nov 2026): the variant has no model.  temporal-offline
-- records knowledge = map, which the graph-agent engine does not implement (Survey/Exploration/Models.lean
-- l. 61, l. 87-89; defect item 38), and the engine is static (engine finding GA-static-dynamics).  The
-- source algorithm is a centralised offline walk over a known snapshot schedule ([Erlebach2021Temporal]
-- p. 2: "we always assume that we know the graphs of all time steps in advance").  Restated after the
-- standalone offline temporal-exploration model (coordinator follow-up of hub task 238).
-- [Adamson2026Exploration] abstract p. 1 (arXiv v2): a temporal graph "with treewidth at most k can be
-- explored by a single agent in O(n^{4/3} k^{9/2} log^{5/2}(n)) snapshots"; the exponents are read
-- from pdftotext, whose formula is garbled, and are NOT VERIFIED against the rendered page.  The
-- withdrawn row was `Claim` with every bound finite (no treewidth measure).

-- **Survey result [Bastide2025Improved]** (role "other"), on the variant "Temporal graphs, schedule known", under the assumptions direction = undirected, dynamics = 1-interval, knowledge = map, termination = perpetual: - agents, memory -, time O(n^{3/2}\\sqrt{\\overline{\\Delta}\\log n}).  Theorem 1.3 (arXiv v2), from every start node, for every always-connected temporal graph with $n^2$ snapshots, where $\\overline{\\Delta}$ (their $D$) is the average temporal maximum degree: the average over the nodes $v$ of the largest degree of $v$ in any snapshot. If every snapshot has maximum degree at most $\\Delta$ then $\\overline{\\Delta} \\le \\Delta$, which gives $O(n^{3/2}\\sqrt{\\Delta\\log n})$ (Corollary 1.4), and $O(n^{3/2}\\sqrt{\\log n})$ for constant $\\Delta$ against the $O(n^{7/4})$ of Erlebach, Kammer, Luo, Sajenko and Spooner. An underlying graph with $m$ edges has $\\overline{\\Delta} \\le 2m/n$ (Corollary 1.5, stated for average degree), which gives $O(n\\sqrt{m\\log n})$: $O(n^{3/2}\\sqrt{\\log n})$ for planar underlying graphs and $O(n^{3/2}\\sqrt{\\mathrm{tw}\\log n})$ for treewidth $\\mathrm{tw}$, against $O(n^{1.8}\\log n)$ and $O(n^{1.5}\\mathrm{tw}^{1.5}\\log n)$ [Erlebach2021Temporal] and $O(n^{7/4}\\log n)$ and $O(\\mathrm{tw}\\,n^{3/2}\\log n)$ by Adamson, Gusev, Malyshev and Zamaraev, the last three as reported by [Bastide2025Improved]. The bound is below $n^2$ when $\\overline{\\Delta} = o(n/\\log n)$. The key lemma: any set $X$ of nodes contains two nodes joined by a temporal walk within $2\\overline{\\Delta}n/|X|+1$ steps (Lemma 1.8); in each block of $n$ steps a walk then visits about $\\sqrt{|X|/(\\overline{\\Delta}\\log|X|)}$ of the $|X|$ nodes not yet visited (Lemma 3.2). The authors state, without a detailed proof, that the walk can be computed in polynomial time. Preprint.
-- Not stated (hub task 238, ruling of 22 Nov 2026): the variant has no model.  temporal-offline
-- records knowledge = map, which the graph-agent engine does not implement (Survey/Exploration/Models.lean
-- l. 61, l. 87-89; defect item 38), and the engine is static (engine finding GA-static-dynamics).  The
-- source algorithm is a centralised offline walk over a known snapshot schedule ([Erlebach2021Temporal]
-- p. 2: "we always assume that we know the graphs of all time steps in advance").  Restated after the
-- standalone offline temporal-exploration model (coordinator follow-up of hub task 238).
-- [Bastide2025Improved] p. 1: "if each graph G_t is connected, then there exists an exploration of G
-- in O(n^{3/2} sqrt(D log n))", D the average temporal maximum degree (p. 3).  The withdrawn row was
-- `Claim` with every bound finite (no D measure).

-- **Survey result [Meintrup2026Nearly]** (role "other"), on the variant "Temporal graphs, schedule known", under the assumptions direction = undirected, dynamics = 1-interval, knowledge = map, termination = perpetual: - agents, memory -, time O(\\overline{\\Delta}n\\log^3(1+n/\\overline{\\Delta})).  Theorem 1 (arXiv v1), for every always-connected temporal graph with a sufficiently long lifetime, where $\\overline{\\Delta}$ (their $D$) is the average temporal maximum degree; the walk is computed deterministically in polynomial time (Proposition 2). Each node is first split into a path of copies so that every snapshot has maximum degree $O(\\overline{\\Delta})$ (Lemma 2.2). In each phase a walk over blocks of growing length, chosen by a flow argument and the method of conditional expectations, visits an $\\Omega(1/(\\overline{\\Delta}\\log(1+n/\\overline{\\Delta})))$ fraction of the unvisited nodes (Corollary 3.5). The walk starts where the algorithm chooses; from a given start node it needs at most $n-1$ more steps (Lemma 2.1; our remark). It gives $O(n\\log^3 n)$ for bounded snapshot degree and for underlying graphs with $O(n)$ edges (planar, bounded treewidth, excluding a fixed minor), against $O(n^{3/2}\\sqrt{\\log n})$ [Bastide2025Improved]. Preprint.
-- Not stated (hub task 238, ruling of 22 Nov 2026): the variant has no model.  temporal-offline
-- records knowledge = map, which the graph-agent engine does not implement (Survey/Exploration/Models.lean
-- l. 61, l. 87-89; defect item 38), and the engine is static (engine finding GA-static-dynamics).  The
-- source algorithm is a centralised offline walk over a known snapshot schedule ([Erlebach2021Temporal]
-- p. 2: "we always assume that we know the graphs of all time steps in advance").  Restated after the
-- standalone offline temporal-exploration model (coordinator follow-up of hub task 238).
-- [Meintrup2026Nearly] Theorem 1 and Proposition 2, p. 1 (arXiv v1): every always-connected
-- temporal graph with a sufficiently long lifetime is explored in O(D n log^3(1+n/D)) steps, D the
-- average temporal maximum degree; the walk is computed offline from the known schedule.  Survey
-- version 2026-12-23; not stated, like the row [Bastide2025Improved] (no D measure).

-- **Survey lower bound [Erlebach2021Temporal]** on the measure `time`: at least \\Omega(n^2).  Bottleneck: adversarial edge changes.  
-- Not stated (hub task 238, ruling of 22 Nov 2026): the variant has no model.  temporal-offline
-- records knowledge = map, which the graph-agent engine does not implement (Survey/Exploration/Models.lean
-- l. 61, l. 87-89; defect item 38), and the engine is static (engine finding GA-static-dynamics).  The
-- source algorithm is a centralised offline walk over a known snapshot schedule ([Erlebach2021Temporal]
-- p. 2: "we always assume that we know the graphs of all time steps in advance").  Restated after the
-- standalone offline temporal-exploration model (coordinator follow-up of hub task 238).
-- [Erlebach2021Temporal] Lemma 3.1 p. 9: "an infinite family ... n = 2r vertices that requires
-- Omega(n^2) time steps".  The withdrawn shape `NeedsOmegaTime M (fun w => M.size w ^ 2)` was right;
-- only the model is missing.

-- **Survey lower bound [Carnevale2026Hiding]** on the measure `time`: at least \\Omega(\\Delta n(1+\\log(n/\\Delta))).  Bottleneck: adversarial edge changes.  Theorem 1.1 (arXiv v1). In each phase of $\\Theta(\\Delta n)$ steps, a cycle whose missing edge advances by one position per step lets the agent enter fewer than half of $\\Theta(\\Delta)$ branches; between phases the nodes not yet visited are reassigned among the branches along walks on an expander, which allows $\\Theta(1+\\log(n/\\Delta))$ phases. One construction thus combines the $\\Omega(\\Delta n)$ of chained rotating stars [Erlebach2021Temporal] and the $\\Omega(n\\log n)$ known for planar underlying graphs of maximum degree 3 whose snapshots are paths (Adamson, Gusev, Malyshev and Zamaraev, strengthening degree 4 of Erlebach, Hoffmann and Kammer), both as reported by [Carnevale2026Hiding] and [Bastide2025Improved]; for constant $\\Delta$ it adds nothing to $\\Omega(n\\log n)$. It answers Problem 5.1 of [Bastide2025Improved], as they state. Preprint.
-- Not stated (hub task 238, ruling of 22 Nov 2026): the variant has no model.  temporal-offline
-- records knowledge = map, which the graph-agent engine does not implement (Survey/Exploration/Models.lean
-- l. 61, l. 87-89; defect item 38), and the engine is static (engine finding GA-static-dynamics).  The
-- source algorithm is a centralised offline walk over a known snapshot schedule ([Erlebach2021Temporal]
-- p. 2: "we always assume that we know the graphs of all time steps in advance").  Restated after the
-- standalone offline temporal-exploration model (coordinator follow-up of hub task 238).
-- [Carnevale2026Hiding] Thm 1.1 p. 2: "For all integers n and Delta with Delta_0 <= Delta <= n - 1
-- there is an always-connected temporal graph ... underlying graph has maximum degree at most Delta
-- ... at least gamma Delta n (1 + log(n/Delta))".  Besides the missing model the withdrawn row had
-- two errors: (a) `M.degree w` is the instance's degree bound D, not the maximum degree of the
-- underlying graph (graph-agent engine finding: rows read D, not Delta); (b) `NeedsOmegaTime` lets the prover choose the
-- world, so Delta = n - 1 meets it with Erlebach's Omega(n^2), and the "for every Delta" quantifier,
-- the content of the theorem, is lost.  Faithful restatement: for every Delta >= Delta_0, a worst
-- case at every n >= Delta + 1 with underlying maximum degree <= Delta (per-Delta Omega form).

-- **Survey optimality**: the measure `memory` of the variant "Temporal graphs, schedule known" is unknown.  Not a memory question.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Temporal graphs, schedule known" is tight.  $\\Theta(n^2)$ in the worst case. When every snapshot has maximum degree at most $\\Delta$ the bounds are $\\Omega(\\Delta n(1+\\log(n/\\Delta)))$ [Carnevale2026Hiding] and $O(\\Delta n\\log^3(1+n/\\Delta))$ [Meintrup2026Nearly], a gap of a factor $O(\\log^2(1+n/\\Delta))$; both are preprints.
-- Not stated (hub task 238, ruling of 22 Nov 2026): the variant has no model.  temporal-offline
-- records knowledge = map, which the graph-agent engine does not implement (Survey/Exploration/Models.lean
-- l. 61, l. 87-89; defect item 38), and the engine is static (engine finding GA-static-dynamics).  The
-- source algorithm is a centralised offline walk over a known snapshot schedule ([Erlebach2021Temporal]
-- p. 2: "we always assume that we know the graphs of all time steps in advance").  Restated after the
-- standalone offline temporal-exploration model (coordinator follow-up of hub task 238).
-- Upper half = the Erlebach result row (n^2, Michail-Spirakis), lower half = Erlebach Lemma 3.1
-- p. 9; the Delta remark agrees with [Carnevale2026Hiding] p. 2 ("Since Delta_s <= Delta, Theorem 1.1
-- is a lower bound for the bounded snapshot degree setting as well").

-- **Open question of the survey**: Tight bounds when the underlying graph is a grid, has bounded degree or is planar [Erlebach2021Temporal]. For bounded degree and for planar underlying graphs the best bounds known are $\\Omega(n\\log n)$ and $O(n\\log^3 n)$ [Meintrup2026Nearly]; the upper bound holds for grids too.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: For underlying maximum degree $\\Delta$, close the factor $O(\\log^2(1+n/\\Delta))$ between $\\Omega(\\Delta n(1+\\log(n/\\Delta)))$ [Carnevale2026Hiding] and $O(\\Delta n\\log^3(1+n/\\Delta))$ [Meintrup2026Nearly]; for constant $\\Delta$ the bounds are $\\Omega(n\\log n)$ and $O(n\\log^3 n)$. The upper bound needs only that every snapshot has maximum degree at most $\\Delta$.
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: When at most $\\mu$ edges are missing in each snapshot, remove the factor $\\mu$ between $O(\\mu n\\log\\mu)$ [Lahtin2026Exploration] and $\\Omega(n\\log\\mu)$ (as reported by [Lahtin2026Exploration]).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end temporal_offline

end exploration

end Claims
