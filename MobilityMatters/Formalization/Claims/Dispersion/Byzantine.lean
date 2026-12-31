module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `byzantine` of the family `dispersion`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/Dispersion.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace dispersion
-- The survey's problem `dispersion`: Dispersion
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section byzantine
-- Variant "Weak Byzantine agents".
-- Audit #199 (coordinator ruling of 19 Nov 2026): the generated model gives the agents no n
-- (GA-known-n) and faulty agents may jump (GA-byz-move); the [Molla2021ByzantineGraphs] row is
-- NOT STATED below until planned tasks 141 (extended) and 355.  The lower bounds
-- `obligation_lb_Kshemkalyani2019Efficient_byzantine_0` and
-- `obligation_lb_Augustine2018Tradeoffs_byzantine_2` stay stated for every k: non-vacuous only
-- once the model has a solver (#199).  A proof of the memory bound in this model is by the
-- identifier charge (`labelCharge` of `composeTCounted`), not by [Augustine2018Tradeoffs] Thm 2's
-- pigeonhole argument (labels are in the view, not in the counted state).  The impossibility of
-- [Molla2021ByzantineGraphs] Thm 8 (p.19) is not applicable for k <= n (fn 12 p.19;
-- ceil(k/n) = 1 forces f >= k).

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = weak-byzantine, ids = unique, timing = sync. -/
def assumptions_byzantine : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "weak-byzantine"), ("ids", "unique"), ("timing", "sync")]

-- **Survey result [Molla2021ByzantineGraphs]** (role "best"), on the variant "Weak Byzantine agents", under the assumptions communication = local, count = k-le-n, direction = undirected, dynamics = static, faults = weak-byzantine, ids = unique, timing = sync: - agents, memory -, time \\tilde O(n^9).  Conditions the survey records for this result: $k = n$; knows $n$; $f \\le \\lfloor n/2 \\rfloor - 1$.  Introductory and current best on general graphs. Precisely $O(n^4\\cdot|\\Lambda_{good}|\\cdot X(n))$ rounds for arbitrary configurations, $|\\Lambda_{good}|$ the length of the largest honest identifier; $O(n^4)$ if the agents start gathered; $O(n^3)$ gathered with $f \\le \\lfloor n/3\\rfloor - 1$; $O((f + |\\Lambda|)\\cdot X(n))$ for $f = O(\\sqrt n)$. Tolerates $f \\le n-1$ in polynomial time on graphs isomorphic to their quotient graph. Memory per agent is not analysed except for that last algorithm ($O(m\\log n)$ bits).
-- Not stated (reviewed, hub task 199, coordinator ruling of 19 Nov 2026): agents not given n
-- ([Molla2021ByzantineGraphs] p.3, p.12; GA-known-n); Byzantine agents may jump (GA-byz-move).
-- [Molla2021ByzantineGraphs] Thm 2 (p.14): "Byzantine dispersion can be solved in
-- O(n^4 |Lambda_good| X(n)) synchronous rounds in the presence of at most floor(n/2 - 1) weak
-- Byzantine robots when robots start from any arbitrary initial configuration", with
-- |Lambda_good| = O(log n) and X(n) = O~(n^5) (p.4, Table 1 p.5).  Sect. 1.1 (p.3): "Each robot
-- knows the value of n"; its Phase 1 is the gathering of its reference [24] "on any graph of
-- known size n" and "All non-Byzantine robots wait for T1 rounds" (sect. 3.1, p.12).  The model
-- has `knowledge := .none`, and `composeTCounted` never reads `knowsBound` (`Compose.lean`;
-- no graph-agent knowledge value gives the exact n: `BoundN` gives N >= n only).  A faulty
-- agent's position at t + 1 is unconstrained (`Faults/WeakByzantine.lean`), while the source's robots
-- move "to an adjacent node" (p.3).  Restated unchanged once the counted builder reads the
-- exact n (planned task 141, extended) and faulty agents move along edges (planned task 355).

/-- **Survey lower bound [Kshemkalyani2019Efficient]** on the measure `time`: at least \\Omega(k).  Bottleneck: distance.  Fault-free bound; no Byzantine-specific time lower bound is known. -/
-- The precondition: fault-free bound ($f = 0$).
-- The precondition: a path with all $k$ agents on one endpoint.
def obligation_lb_Kshemkalyani2019Efficient_byzantine_0 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w)

-- **Survey lower bound [Molla2021ByzantineGraphs]** on the measure `time`: at least \\text{impossible}.  Bottleneck: indistinguishable Byzantine agents.  The Byzantine agents can behave exactly like honest agents and occupy nodes, so the honest agents cannot reach the balanced target.
-- The precondition: $\\lceil k/n\\rceil > \\lceil (k-f)/n\\rceil$.
-- The precondition: weak Byzantine agents.
-- The precondition: deterministic.
-- The precondition: even with known $n$, $k$ and $f$.
-- The survey records this bound as *impossible*, under preconditions
-- the model cannot state (they restrict the claim to a sub-family or
-- a sub-case), so no proposition is stated for it; the survey's own
-- words are in the text above.

/-- **Survey lower bound [Augustine2018Tradeoffs]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Augustine2018Tradeoffs_byzantine_2 (M : Model) (hassumptions : M.assumptions = assumptions_byzantine) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

-- **Survey optimality**: the measure `memory` of the variant "Weak Byzantine agents" is unknown.  Memory is not bounded in the general-graph algorithms.
-- The survey does not record this measure as tight (unknown), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Weak Byzantine agents" is gap.  Polynomial, but $\\tilde O(n^9)$ versus $\\Omega(n)$; the bottleneck is Byzantine gathering.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Faster Byzantine dispersion on general graphs: the time is dominated by Byzantine gathering, and the authors ask whether building a map before settling is necessary [Molla2021ByzantineGraphs].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Tolerating more than $n/2$ weak Byzantine agents on general graphs (possible only on the restricted class so far) [Molla2021ByzantineGraphs].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Byzantine dispersion with bounded memory per agent, on trees, with $k < n$, or under asynchrony: nothing is known [Molla2020WeakRing] [Chand2023FaultTolerant].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end byzantine

end dispersion

end Claims
