module

public import MobilityMatters.Formalization.Framework.Omega
public import MobilityMatters.Formalization.TeamFromInstance.Core

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `known_n` of the family `exploration`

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

section known_n
-- Variant "Exploration with stop when $n$ is known".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, knowledge = bound-n, termination = stop. -/
def assumptions_known_n : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("knowledge", "bound-n"), ("termination", "stop")]

/-- **Survey result [Reingold2008Undirected]** (role "best"), on the variant "Exploration with stop when $n$ is known", under the assumptions direction = undirected, dynamics = static, knowledge = bound-n, termination = stop: - agents, memory O(\\log n), time n^{O(1)}.  Introductory and current best. A log-space constructible universal exploration sequence [Koucky2002Backtracking] guides a walk through all nodes; the consequence for agents is stated by [Disser2019Pebbles]. -/
-- The survey writes the time as a polynomial of unstated degree (or a soft-O,
-- `n^{O(1)}`), so the bound has an existential exponent `p`: the time is
-- `O((M.size + 1) ^ p)` for one `p`.
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Reingold2008Undirected_known_n_0 (M : Model) (hassumptions : M.assumptions = assumptions_known_n) : Prop :=
  ∃ p : ℕ, ClaimT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => (M.size w + 1) ^ p))

/-- **Survey result [Pattanayak2026Rendezvous]** (role "other"), on the variant "Exploration with stop when $n$ is known", under the assumptions direction = undirected, dynamics = static, knowledge = bound-n, termination = stop: - agents, memory \\text{unbounded}, time O(N^4\\log N).  Conditions the survey records for this result: backtracking: the agent learns the port by which it entered; non-explicit: exploration sequence found by exhaustive local search.  Preprint. Remark 5.5: derandomized lazy Metropolis walk visits all nodes within $O(N^4\\log N)$ rounds for any known upper bound $N \\ge n$, matching the $\\Omega(n^4)$ lower bound up to $O(\\log n)$ when $N = O(n)$ (but using unbounded memory and exhaustive search, unlike the explicit $O(\\log n)$-bit algorithm of [Reingold2008Undirected]). -/
-- Remark 5.5 (p. 23): the agent visits every node and then stops within O(N^4 log N)
-- rounds. The given upper bound N is M.size w in this model. Memory is unconstrained.
def obligation_Pattanayak2026Rendezvous_known_n_1 (M : Model) (hassumptions : M.assumptions = assumptions_known_n) : Prop :=
  Claim M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => M.size w ^ 4 * Nat.log2 (M.size w)))

/-- **Survey lower bound [Disser2019Pebbles]** on the measure `memory`: at least \\omega((\\log n)^{1-\\varepsilon}).  Bottleneck: trap graphs.  Corollary 25 of [Disser2019Pebbles]: with $O((\\log n)^{1-\\varepsilon})$ bits an agent needs $\\Omega(\\log\\log n)$ pebbles. -/
-- The precondition: for every constant $\\varepsilon>0$.
-- The precondition: the agent may depend on $n$: it must explore all graphs with at most $n$ nodes.
-- The precondition: no pebbles; deterministic.
-- [Disser2019Pebbles] Corollary 25, p. 33 (from Thm 24): "An agent with O((log n)^{1−ε}) bits
-- of memory for an arbitrary constant ε > 0 needs Ω(log log n) pebbles to explore every graph
-- with at most n vertices."  With no pebbles, therefore, no such agent explores every graph with
-- at most n vertices.  This is Corollary 25 as printed: for every ε > 0 the memory is NOT
-- O((log n)^{1−ε}); the survey's ω((log n)^{1−ε}) (an eventual, little-omega reading) is stronger
-- and is not stated.  In `model_known_n` (`composeKnown`, knowledge bound-n: `withBoundFixed`,
-- Formalization/BoundedKnowledge.lean l. 24-36) a world is `(w, N)`, `size (w, N) = N` is the
-- announced bound and an algorithm is a family `N ↦ A_N` admitted on the graphs with at most N
-- nodes, as the source's "explore every graph with at most n vertices".  Floor and log base are
-- absorbed by the O.  Memory under bound-n is the declared state count; the entry port is
-- uncounted storage of log2(D+1) bits (engine finding GA-boundn-bits), which does not affect a
-- lower bound whose trap graphs have bounded degree.  On the oriented cycle the arrival port
-- carries no information (finding E4), so the row is provable in the model (planned hub task
-- 395).
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 235, from #47 D2).
def obligation_lb_Disser2019Pebbles_known_n_0 (M : Model) (hassumptions : M.assumptions = assumptions_known_n) : Prop :=
  ∀ ε : ℝ, 0 < ε → QuestionT M (Bound.finite) (Bound.finite) (Bound.bigO (fun w => ⌊((Nat.log2 (M.size w) : ℝ) ^ (1 - ε))⌋₊)) (Bound.finite)

/-- **Survey lower bound [Pattanayak2026Rendezvous]** on the measure `time`: at least \\Omega(n^4).  Bottleneck: exploration.  Preprint. Adapts the universal-traversal-sequence lower bound of Borodin, Ruzzo and Tompa (1992) to an agent with entry-port feedback. -/
-- The precondition: Corollary 3.6: for every $n \\ge 7$, at least $(1-o(1))n^4/64$ edge traversals and rounds on a two-sheet cover of $K_q$ ($q = \\lfloor(n-1)/2\\rfloor$) with one hidden edge subdivided.
-- The precondition: holds even when $n$ is known, the agent learns entry ports, and memory is unbounded.
def obligation_lb_Pattanayak2026Rendezvous_known_n_1 (M : Model) (hassumptions : M.assumptions = assumptions_known_n) : Prop :=
  NeedsOmegaTime M (fun w => (M.size w ^ 4))

-- **Survey optimality**: the measure `memory` of the variant "Exploration with stop when $n$ is known" is near.  $O(\\log n)$ versus $\\omega((\\log n)^{1-\\varepsilon})$: a $(\\log n)^{\\varepsilon}$ factor.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Exploration with stop when $n$ is known" is gap.  With unbounded memory and exhaustive search, $O(N^4\\log N)$ against $\\Omega(n^4)$ [Pattanayak2026Rendezvous] (preprint); with $O(\\log n)$ bits (explicit), $n^{O(1)}$ [Reingold2008Undirected] with a large exponent.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Is $\\Omega(\\log n)$ bits necessary when $n$ is known? The trap arguments [Fraigniaud2005Automaton] are stated for agents that know nothing. -/
-- The question asks whether logarithmic working memory is necessary.
-- State the lower bound over algorithms solving all admitted instances;
-- in the bounded-knowledge model, size is the announced graph-size bound.
def open_known_n_exploration_0 (M : Model) (hassumptions : M.assumptions = assumptions_known_n) : Prop :=
  NeedsOmega M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.size w))

-- **Open question of the survey**: Is there an explicit deterministic exploration procedure of length $\\tilde O(n^4)$ [Pattanayak2026Rendezvous]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end known_n

end exploration

end Claims
