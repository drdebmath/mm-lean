module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `labelled` of the family `rendezvous`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Rendezvous.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace rendezvous
-- The survey's problem `rendezvous`: Rendezvous
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section labelled
-- Variant "Labelled agents, arbitrary finite graphs".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, graph-size = finite, ids = unique, timing = sync. -/
def assumptions_labelled : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("graph-size", "finite"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Dessmark2006Deterministic]** (role "introductory"), on the variant "Labelled agents, arbitrary finite graphs", under the assumptions direction = undirected, dynamics = static, graph-size = finite, ids = unique, timing = sync: - agents, memory -, time O(n^5\\sqrt{\\tau\\log \\lambda}\\,\\log n+n^{10}\\log^2 n\\log \\lambda).  Conditions the survey records for this result: memory unbounded; local computation free.  Theorem 4.3: polynomial in $n$, $\\tau$ and $\\log\\lambda$. Not constructive in the computational sense: each agent finds, by exhaustive local search, a combinatorial object whose existence is proved by the probabilistic method; only moves are counted. -/
-- Restated by review (coordinator, 27 Dec 2026): the time is `O(n¹⁰ log² n log λ)` rounds from the later start,
-- for every start delay.  This is the second term of [Dessmark2006Deterministic] Theorem 4.3,
-- `O(n⁵ √(τ log λ) log n + n¹⁰ log² n log λ)`, so the row is STRONGER than the theorem: the delay `τ` is a
-- quantity of the run and not of the instance, and the row asks for a bound without it.
-- `log n` is `⌊log₂ n⌋ + 1` and `log λ` is `⌊log₂ λ⌋ + 1`, `λ` the smaller label.  The row asks for some
-- algorithm, not for that of the source.  Read on the admitted instances (`ClaimT`).
def obligation_Dessmark2006Deterministic_labelled_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite)
      (Bound.bigO (fun w => M.size w ^ 10 * (Nat.log2 (M.size w) + 1) ^ 2 * (Nat.log2 (M.minLabel w) + 1)))

/-- **Survey result [Kowalski2008Meet]** (role "other"), on the variant "Labelled agents, arbitrary finite graphs", under the assumptions direction = undirected, dynamics = static, graph-size = finite, ids = unique, timing = sync: - agents, memory -, time O(\\log^3 \\lambda+n^{15}\\log^{12}n).  Conditions the survey records for this result: backtracking: the agent learns the port by which it entered; memory unbounded; local computation free.  Corollary 4.1; the first bound independent of $\\tau$, answering the question of [Dessmark2006Deterministic]. The cover walk it uses runs shorter cover walks recursively and goes back along them, so it needs backtracking (Section 4.1.2). Like [Dessmark2006Deterministic] it is deterministic but not explicit: each agent finds by exhaustive local search a walk whose existence is proved by the probabilistic method. The same algorithm gathers $k$ labelled agents. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Kowalski2008Meet_labelled_1 (M : Model) (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (((Nat.log2 (M.minLabel w) + 1) ^ 3) + ((M.size w ^ 15) * (Nat.log2 (M.size w) ^ 12)))))

/-- **Survey result [TaShma2014Deterministic]** (role "other"), on the variant "Labelled agents, arbitrary finite graphs", under the assumptions direction = undirected, dynamics = static, graph-size = finite, ids = unique, timing = sync: - agents, memory -, time \\tilde O(n^5\\log \\lambda).  Independent of $\\tau$ and needs no backtracking, but not explicit: it relies on universal traversal sequences that are only known to exist. Checked in the paper. ([Xin2007Faster] wrongly says it uses backtracking.) Best peer-reviewed bound, and best bound for agents that do not learn entry ports. -/
-- The survey writes the time as a polynomial of unstated degree (or a soft-O,
-- `\\tilde O(n^5\\log \\lambda)`), so the bound has an existential exponent `p`: the time is
-- `O(((M.size ^ 5) * (Nat.log2 (M.minLabel) + 1)) * (Nat.log2 (M.size) + 1) ^ p)` for one `p`.
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_TaShma2014Deterministic_labelled_2 (M : Model) (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  ∃ p : ℕ, ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => ((M.size w ^ 5) * (Nat.log2 (M.minLabel w) + 1)) * (Nat.log2 (M.size w) + 1) ^ p))

/-- **Survey result [Pattanayak2026Rendezvous]** (role "best"), on the variant "Labelled agents, arbitrary finite graphs", under the assumptions direction = undirected, dynamics = static, graph-size = finite, ids = unique, timing = sync: - agents, memory -, time O(n^4\\log n + n^2\\log\\lambda).  Conditions the survey records for this result: backtracking: the agent learns the port by which it entered; memory unbounded; local computation free (exhaustive search).  Preprint. Theorem 1.3 (Algorithm Windows): agents know nothing about the graph or the other label and start with an arbitrary delay; their $b$ is $\\lfloor\\log\\lambda\\rfloor+1$ here. Uses lazy Metropolis random walks derandomized by exhaustive search (Propositions 5.4 and 5.8, Lemmas 5.9–5.11). On connected four-sheet covers of $K_q$ with known $q$, time drops to $O(n^4 + n^2\\log\\lambda)$ (Corollary 1.4, Proposition 6.1). If agents know both $n$ and both labels, the $n^2\\log\\lambda$ term vanishes and $O(n^4\\log n)$ suffices. -/
-- Read on the admitted instances (`ClaimT`, defect queue item 30): a `Claim` would
-- read the memory and time bounds on every world of the model.
def obligation_Pattanayak2026Rendezvous_labelled_3 (M : Model) (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  ClaimT M (Bound.finite) (Bound.finite) (Bound.finite) (Bound.bigO (fun w => (((M.size w ^ 4) * Nat.log2 (M.size w)) + ((M.size w ^ 2) * (Nat.log2 (M.minLabel w) + 1)))))

/-- **Survey lower bound [Pattanayak2026Rendezvous]** on the measure `time`: at least \\Omega(n^4).  Bottleneck: exploration.  Preprint. Raises the exponent from 2 [Dessmark2006Deterministic] to 4 by combining the hidden-edge linear-algebra argument of Borodin, Ruzzo and Tompa (1992) on two-sheet covers of $K_q$ with the cover-joining construction of [Dessmark2006Deterministic]. -/
-- The precondition: Theorem 1.1: for every $n \\ge 12$ and any two distinct labels, a graph built by joining two two-sheet covers of $K_q$ ($q = \\lfloor n/4\\rfloor$) through edges hidden from each agent's solo walk; $(1-o(1))n^4/1024$ rounds and edge traversals.
-- The precondition: holds even with simultaneous start, known $n$ and both labels, entry-port feedback, unbounded memory, and distinct algorithms for the two agents; diameter at most 7 ($(q-1)$-regular when $4 \\mid n$).
-- The precondition: Theorem 4.2 gives the same quartic order when both the diameter and the initial distance are 7; Remark 3.5 gives $\\Omega(m^2)$ on sparse regular graphs with $m$ edges.
def obligation_lb_Pattanayak2026Rendezvous_labelled_0 (M : Model) (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  NeedsOmegaTime M (fun w => (M.size w ^ 4))

/-- **Survey lower bound [Pattanayak2026Rendezvous]** on the measure `time`: at least \\Omega(n^2\\log\\lambda/\\log n).  Bottleneck: symmetry breaking.  Preprint. Raises the label-dependent lower bound from $\\Omega(n\\log\\lambda)$ on rings [Dessmark2006Deterministic] to $\\Omega(n^2\\log\\lambda/\\log n)$ on arbitrary graphs of even size (or divisible by 3). -/
-- The precondition: Theorem 1.2 and Corollary 3.10: for every even $n \\ge 6$ and every label length $b \\ge 3$ (their $b$ is $\\lfloor\\log\\lambda\\rfloor+1$ here), some two labels of length $b$ require $\\Omega(n^2\\log\\lambda/\\log n)$ rounds on graphs of diameter 3 and initial distance 3.
-- The precondition: holds even with simultaneous start and known $n$ and label set $\\Lambda$; extends to odd $n \\ge 9$ divisible by 3 (Remark 3.11).
-- The bound is in the labels or the initial distance: it is stated with the
-- growth clause (`NeedsOmegaTimeT M`), instances on which the bound itself grows.
def obligation_lb_Pattanayak2026Rendezvous_labelled_1 (M : Model) (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  NeedsOmegaTimeT M (fun w => (((M.size w ^ 2) * (Nat.log2 (M.minLabel w) + 1)) / Nat.log2 (M.size w)))

/-- **Survey lower bound [Dessmark2006Deterministic]** on the measure `time`: at least \\Omega(n^2).  Bottleneck: exploration.   -/
-- The precondition: Theorem 4.4: for all $n$ and all pairs of labels, a regular graph made of two cliques of $n/2$ nodes joined by two swapped edges, ports equal at both ends of each edge.
-- The precondition: holds even with simultaneous start.
def obligation_lb_Dessmark2006Deterministic_labelled_2 (M : Model) (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  NeedsOmegaTime M (fun w => (M.size w ^ 2))

/-- **Survey lower bound [Dessmark2006Deterministic]** on the measure `time`: at least \\Omega(\\log \\lambda).  Bottleneck: symmetry breaking.   -/
-- The precondition: the two-node graph, agents at both ends, simultaneous start: with fewer steps than label bits two labels produce the same move/stay sequence.
-- The precondition: extends to trees (Theorem 2.3).
-- The bound is in the labels or the initial distance: it is stated with the
-- growth clause (`NeedsOmegaTimeT M`), instances on which the bound itself grows.
def obligation_lb_Dessmark2006Deterministic_labelled_3 (M : Model) (hassumptions : M.assumptions = assumptions_labelled) : Prop :=
  NeedsOmegaTimeT M (fun w => (Nat.log2 (M.minLabel w) + 1))

-- **Survey optimality**: the measure `memory` of the variant "Labelled agents, arbitrary finite graphs" is unknown.  Memory is unbounded in these algorithms.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Labelled agents, arbitrary finite graphs" is near.  $O(n^4\\log n + n^2\\log\\lambda)$ versus $\\Omega(n^4 + n^2\\log\\lambda/\\log n)$ (both from [Pattanayak2026Rendezvous], a preprint): a factor $O(\\log n)$ for even $n$ and $n$ divisible by 3 (and for all $n$ when $\\log\\lambda = O(n^2\\log n)$). The peer-reviewed gap remains $\\tilde O(n^5\\log\\lambda)$ [TaShma2014Deterministic] versus $\\Omega(n^2+\\log\\lambda)$ [Dessmark2006Deterministic].
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the $O(\\log n)$ gap between $\\Omega(n^4)$ and $O(n^4\\log n)$ for short labels [Pattanayak2026Rendezvous]; removing the $\\log n$ factor requires edge-universal words of length $O(n^4)$ for dense $\\pi$-symmetric graphs (Proposition 6.2 of [Pattanayak2026Rendezvous]).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Match $\\tilde O(n^4 + n^2\\log\\lambda)$ without learning entry ports, or with polynomial-time local computation [Pattanayak2026Rendezvous] (open problem of [Pelc2019Survey] for constructive optimal-time rendezvous).
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Close the gap between $\\Omega(n^2\\log\\lambda/\\log n)$ and $O(n^2\\log\\lambda)$ in the label-length term, and extend the lower bound to all $n$ (not only multiples of 2 or 3) [Pattanayak2026Rendezvous].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: What is the minimum time of rendezvous when the initial distance is 4, 5 or 6 [Pattanayak2026Rendezvous]?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end labelled

end rendezvous

end Claims
