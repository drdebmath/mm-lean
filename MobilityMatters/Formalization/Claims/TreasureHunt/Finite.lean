module

public import MobilityMatters.Formalization.Framework.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `finite` of the family `treasure-hunt`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/TreasureHunt.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace treasure_hunt
-- The survey's problem `treasure-hunt`: Treasure hunt
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section finite
-- Variant "Anonymous finite graphs".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = finite. -/
def assumptions_finite : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "finite")]

-- **Survey result [TaShma2014Deterministic]** (role "introductory"), on the variant "Anonymous finite graphs", under the assumptions direction = undirected, dynamics = static, graph-size = finite: - agents, memory -, time O(n^{2\\theta}).  Conditions the survey records for this result: the treasure may appear after the agent starts; backtracking: the agent sees its entry port; $\\Delta$-regular graphs, $\\Delta \\ge 3$ fixed.  Theorem 3.2: an infinite strongly universal exploration sequence with cover time $O(n^{2\\theta})$, $\\theta$ the exponent of Reingold's universal exploration sequences; explicit when those are. Proved for $\\Delta$-regular graphs; arbitrary degrees are reduced to them by adding self-loops up to degree $n$ (Section 1.5), which needs sequences for $n$-regular graphs.
-- Not stated (hub task 319, coordinator ruling of 23 Nov 2026, F1): the treasure may appear
-- after the agent starts.  [TaShma2014Deterministic] Thm 3.2 p.11: if ordinary universal
-- exploration sequences of length O(n^theta) exist for every n on connected d-regular graphs
-- (d >= 3 fixed) of at most n vertices, there is an infinite strongly universal exploration
-- sequence with cover time O(n^(2 theta)) from every suffix, polynomially constructible when
-- the ordinary ones are; sect. 1.2 pp.2-3 measures the delay after the treasure appears,
-- whatever the agent did before; sect. 1.5 p.5 pads to degree n with virtual self-loops and
-- needs the matching n-regular family.
-- The variant's model (`Survey/TreasureHunt/Models/Finite.lean`) has an initially present
-- treasure (`appearance := .initial`), no regular-degree guard, `team := .any` (only agent 0 is
-- tested) and no slot count from a later activation; `start := .delay` delays the agent, not
-- the treasure.  The family reader (`treasureHuntRead` and `meaning.holdsAt` in
-- `Assemble/GraphAgents/Assumptions/Family/TreasureHunt/Goal.lean`) reads `treasureHuntRead e`
-- in `holdsAt` and ignores `t`, and `Specs.FindsTreasure` is eventual
-- reach, so every solving algorithm meets `Compose.TimeBound` with t = 0: a time bound stated over
-- this model would be vacuous.  Restate after the delayed-target slot semantics for one hunter
-- with the regular-degree guard (coordinator follow-up of hub task 319).

-- **Survey result [Xin2007Faster]** (role "other"), on the variant "Anonymous finite graphs", under the assumptions direction = undirected, dynamics = static, graph-size = finite: - agents, memory -, time O(n^{\\theta(1+1/a)}).  Conditions the survey records for this result: the treasure may appear after the agent starts; backtracking: the agent sees its entry port; $\\Delta$-regular graphs, $\\Delta \\ge 3$ fixed.  For any fixed integer $a \\gg 1$; with backtracking (the agent sees the entry port). Proved for $\\Delta$-regular graphs (Theorem 4); arbitrary degrees by a remark. The best peer-reviewed bound; recovered as Corollary 7.1 of [Xin2026Faster].
-- Not stated (hub task 319, coordinator ruling of 23 Nov 2026, F2): the treasure may appear
-- after the agent starts.  [Xin2007Faster] (arXiv version) Thm 4 p.14: for an "arbitrary
-- large, but fixed" integer lambda, under the same premise of ordinary universal exploration
-- sequences of length O(n^theta) on fixed-degree regular graphs, an infinite polynomially
-- constructible strongly universal exploration sequence with cover time
-- O_lambda(n^(theta (1 + 1/lambda))) from every suffix; arbitrary degrees by the remark of
-- p.5.
-- The variant's model (`Survey/TreasureHunt/Models/Finite.lean`) has an initially present
-- treasure (`appearance := .initial`), no regular-degree guard, `team := .any` (only agent 0 is
-- tested) and no slot count from a later activation; `start := .delay` delays the agent, not
-- the treasure.  The family reader (`treasureHuntRead` and `meaning.holdsAt` in
-- `Assemble/GraphAgents/Assumptions/Family/TreasureHunt/Goal.lean`) reads `treasureHuntRead e`
-- in `holdsAt` and ignores `t`, and `Specs.FindsTreasure` is eventual
-- reach, so every solving algorithm meets `Compose.TimeBound` with t = 0: a time bound stated over
-- this model would be vacuous.  Restate after the delayed-target slot semantics for one hunter
-- with the regular-degree guard (coordinator follow-up of hub task 319).

-- **Survey result [Xin2026Faster]** (role "best"), on the variant "Anonymous finite graphs", under the assumptions direction = undirected, dynamics = static, graph-size = finite: - agents, memory -, time O(n^{\\theta}\\log n\\,(\\log\\log n)^{1+\\varepsilon}).  Conditions the survey records for this result: the treasure may appear after the agent starts; backtracking: the agent sees its entry port; $\\Delta$-regular graphs, $\\Delta \\ge 3$ fixed.  Preprint. Theorem 1.1 and Corollary 8.1: one explicit infinite strongly universal exploration sequence, for every fixed $\\varepsilon > 0$; the agent knows neither $n$ nor when the treasure appears. Theorem 6.1 gives the same with any fixed number of iterated logarithms, and the simpler periods of Section 6.1 give $O(n^{\\theta}\\log^2 n)$. Arbitrary degrees (Proposition 8.2): the agent simulates the sequence on the cubic multigraph with $2m$ nodes that replaces each node by a cycle of $\\deg(v)$ nodes, one move or stay per step, and finds the treasure within $O(m^{\\theta_3}\\log m\\,(\\log\\log m)^{1+\\varepsilon})$ steps, $\\theta_3$ the exponent of universal exploration sequences for cubic multigraphs; $O(n^{2\\theta_3}\\log n\\,(\\log\\log n)^{1+\\varepsilon})$ on simple graphs.
-- Not stated (hub task 319, coordinator ruling of 23 Nov 2026, F3): the treasure may appear
-- after the agent starts.  [Xin2026Faster] (preprint) Thm 1.1 p.2 and Cor 8.1 p.12: for each
-- fixed epsilon > 0, under the premise of polynomial-time ordinary universal exploration
-- sequences of length O(n^theta) on fixed-degree regular graphs, an explicit infinite strongly
-- universal exploration sequence with delay O_epsilon(n^theta log n (log log n)^(1+epsilon))
-- (regularised logarithms); Thm 6.1 p.10 allows any fixed depth of iterated logarithms.
-- Prop 8.2 p.12 (arbitrary degrees): each vertex becomes a cycle of deg(v) vertices, a cubic
-- multigraph of 2m vertices (m >= 1 edges), one physical step per simulated step, stays
-- included; the bound is O(m^theta_3 log m (log log m)^(1+epsilon)), and
-- O(n^(2 theta_3) log n (log log n)^(1+epsilon)) on simple graphs.
-- The variant's model (`Survey/TreasureHunt/Models/Finite.lean`) has an initially present
-- treasure (`appearance := .initial`), no regular-degree guard, `team := .any` (only agent 0 is
-- tested) and no slot count from a later activation; `start := .delay` delays the agent, not
-- the treasure.  The family reader (`treasureHuntRead` and `meaning.holdsAt` in
-- `Assemble/GraphAgents/Assumptions/Family/TreasureHunt/Goal.lean`) reads `treasureHuntRead e`
-- in `holdsAt` and ignores `t`, and `Specs.FindsTreasure` is eventual
-- reach, so every solving algorithm meets `Compose.TimeBound` with t = 0: a time bound stated over
-- this model would be vacuous.  Restate after the delayed-target slot semantics for one hunter
-- with the regular-degree guard (coordinator follow-up of hub task 319).

-- **Survey lower bound [Pattanayak2026Rendezvous]** on the measure `time`: at least \\Omega(n^4).  Bottleneck: exploration.  Preprint. Adapts the universal-traversal-sequence lower bound of Borodin, Ruzzo and Tompa (1992) to a single agent that learns entry ports.
-- Not stated (Corollary 3.6, p. 14): model_finite's reader ignores the round (#319),
-- so a solving algorithm meets the time bound at round zero on every instance.

-- **Survey optimality**: the measure `memory` of the variant "Anonymous finite graphs" is unknown.  Memory is not studied in these papers.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Anonymous finite graphs" is gap.  $O(n^{\\theta}\\log n\\,(\\log\\log n)^{1+\\varepsilon})$ explicit for fixed-degree graphs ($O(n^{2\\theta_3}\\log n\\,(\\log\\log n)^{1+\\varepsilon})$ on general graphs) [Xin2026Faster] (preprint) against $\\Omega(n^4)$ [Pattanayak2026Rendezvous] (preprint), which holds even when $n$ is known and the treasure is present from the start.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Treasure hunt when the treasure may appear after the agent starts and the agent does **not** see its entry port: \"We do not know if an efficient solution is possible when backtracking is not allowed\" [TaShma2014Deterministic].
-- Not stated (hub task 319, coordinator ruling of 23 Nov 2026, F6).  [TaShma2014Deterministic]
-- sect. 1.2 p.3: "backtracking is not allowed" means that the incoming port is hidden (traversal
-- sequences), not that the agent may not retrace an edge.  The variant's model shows the entry
-- port and places the treasure at round 0, so neither half of the question has a model.
-- It was the placeholder `True`.

-- **Open question of the survey**: Do strongly universal traversal sequences exist? They exist if and only if treasure hunt has a solution independent of the start time [TaShma2014Deterministic].
-- Not stated (hub task 319, coordinator ruling of 23 Nov 2026, F7).  [TaShma2014Deterministic]
-- Def 1.2 p.3: a polynomial p and one infinite traversal word every factor of length p(k) of
-- which is a universal traversal sequence for connected d-regular graphs on k vertices; sect. 4
-- p.14 gives the equivalence with start-time-independent treasure hunt in the traversal setting
-- (no entry port).  Traversal words are not the relative-port exploration words of Thm 3.2, and
-- the model has neither a hidden entry port nor a delayed treasure.  It was the placeholder
-- `True`.

-- **Open question of the survey**: Is there a strongly universal exploration sequence with cover time $O(n^{\\theta})$, or $O(n^{\\theta}\\log n)$, for fixed-degree graphs? [Xin2026Faster] (preprint) reaches $O(n^{\\theta}\\log n\\,(\\log\\log n)^{1+\\varepsilon})$ and shows that its recurrence cannot keep linear length with periods $\\Theta(2^j j)$ (Corollary 10.2), which is \"not a lower bound for arbitrary SUESs\".
-- Not stated (hub task 319, coordinator ruling of 23 Nov 2026, F8).  Both questions are
-- [Xin2026Faster]'s (preprint): an O(n^theta) conversion "remains unresolved here" (sect. 1
-- p.3), and an O(n^theta log n) one is not ruled out (p.20) and "remains open here"
-- (sect. 13, p.23).  Cor 10.2 p.20 rules out uniform linear expansion only for that recurrence
-- with q_j = Theta(2^j (j+1)).  Both bounds are in the ordinary-UES exponent theta, a
-- parameter the model does not have, and the model places the treasure at round 0.  It was
-- the placeholder `True`.

end finite

end treasure_hunt

end Claims
