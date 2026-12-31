module

public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.Framework.OutsideClass

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `directed_hop` of the family `dispersion`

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

section directed_hop
-- Variant "Directed graphs, 1-hop communication".
-- Audit #205 (coordinator ruling of 19 Nov 2026).  `obligation_Italiano2022Directed_directed_hop_0`:
-- exact proof by a request-side estimate BFS (DirectedBFS.lean:1114, task 3; not reachable from the
-- root, pending the coordinator's decision on task 3); [Italiano2022Directed] Algorithm 3 is
-- inexpressible in the engine (out-neighbour view; DirectedBFS round_blind l.1176,
-- broadcast_not_delivered l.1263; GA-dir-in).  `obligation_lb_Italiano2022Directed_directed_hop_3`
-- holds by the identifier charge (DirectedCore:170-172: dBits adds clog2(k + k^2) to every
-- program); not yet proved (task 360).

/-- The variant's assumptions, as the survey records them: communication = h-hop, count = k-le-n, direction = directed, dynamics = static, faults = none, ids = unique, timing = sync. -/
def assumptions_directed_hop : Assumptions :=
  [("communication", "h-hop"), ("count", "k-le-n"), ("direction", "directed"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Italiano2022Directed]** (role "best"), on the variant "Directed graphs, 1-hop communication", under the assumptions communication = h-hop, count = k-le-n, direction = directed, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory O(k\\log(k+\\Delta_{out})), time O(kD).  Conditions the survey records for this result: $h = 1$.  Introductory and current best (Theorem 1(c)): BFS-based; in every $O(D)$ rounds at least one agent settles on an empty node. The bound also holds with $f \\le k$ crashes, with no extra time. -/
-- Reviewed rewriting of the survey's memory (`VALUE_REWRITE`): `O(k\\log(k+\\Delta_{out}))` is read as
-- `O(k\\log(k+\\Delta))`: [Italiano2022Directed] Thm 1(c): since 12 Nov 2026 the variant
-- runs on the directed engine (`Assemble/DirectedAgents.lean`: out-ports only), whose
-- degree parameter `M.degree w` is the maximum out-degree `Δ_out`.
def obligation_Italiano2022Directed_directed_hop_0 (M : Model) (hassumptions : M.assumptions = assumptions_directed_hop) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 ((M.team w + M.degree w))))) (Bound.bigO (fun w => (M.team w * M.diameter w)))

/-- **Survey lower bound [Italiano2022Directed]** on the measure `time`: at least \\Omega(k).  Bottleneck: distance.   -/
-- The precondition: Theorem 3: deterministic.
-- The precondition: a directed cycle.
-- The precondition: stated for any deterministic algorithm, so it holds with 1-hop communication.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the rooted starts, every agent on one node (`Graphs.Rooted` of the instance's start, over `model_directed_hop`): [Italiano2022Directed] Thm 3, p. 4, proved on a directed cycle with all k robots on one node; the witness cycleInst is rooted.
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Italiano2022Directed_directed_hop_0 (M : Model) (hassumptions : M.assumptions = assumptions_directed_hop) (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w) instances

/-- **Survey lower bound [Italiano2022Directed]** on the measure `time`: at least \\Omega(D^2).  Bottleneck: collaborative tree exploration.   -/
-- The precondition: Theorem 4: deterministic, $k = n$, $D = \\omega(1)$.
-- The precondition: a strongly connected digraph built from a tree, after the exploration bound of [Disser2020General].
-- The precondition: stated for any deterministic algorithm, so it holds with 1-hop communication.
-- [Italiano2022Directed] Thm 4, p.5, from [Disser2020General] Thm 2.5 (k = n agents at the
-- root of a tree; arcs both ways).  Transfer from [DHK] Thm 2.5 argued, not checked;
-- D = ceil(sqrt(log n)) there, so D² = Θ(log n) (below Ω(k) where it applies).  [DHK]'s
-- agents have global communication, so the bound holds a fortiori for 1-hop programs.
-- The class: k = n and the rooted starts ([DHK]'s start is rooted; the larger solver
-- class strengthens the row).  `M.diameter` is the largest directed distance.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 205).
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the rooted starts, every agent on one node (`Graphs.Rooted` of the instance's start, over `model_directed_hop`), with k = n: [Italiano2022Directed] Thm 4, p. 5, from [Disser2020General] Thm 2.5 (k = n agents at the root of a tree).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Italiano2022Directed_directed_hop_1 (M : Model) (hassumptions : M.assumptions = assumptions_directed_hop) (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M (fun w => M.diameter w ^ 2) (fun w => M.team w = M.size w ∧ instances w)

/-- **Survey lower bound [Italiano2022Directed]** on the measure `time`: at least \\text{impossible}.  Bottleneck: no backtracking. -/
-- The precondition: Theorem 2: on some digraphs that are not strongly connected.
-- The precondition: a rooted start at a node from which some node is unreachable.
-- The precondition: stated for any deterministic algorithm, so it holds with 1-hop communication.
-- Source: [Italiano2022Directed] Theorem 2 and the Remark after it, p. 4 (see
-- `obligation_lb_Italiano2022Directed_directed_3`); the argument (the robots stay in the nodes
-- reachable from u) does not depend on what the robots see.  The model admits only strongly
-- connected digraphs; the statement is over `model_directed_hop_outside`
-- (`Survey/Dispersion/DirectedOutside.lean`, class `RootedUnreachable`;
-- `model_directed_hop_outside_not_admitted`, task #43).
-- Reviewed row (`CLASS_IMPOSSIBLE_ROWS` of `scripts/formalize.py`, hub task 205, from #43).
def obligation_lb_Italiano2022Directed_directed_hop_2 (M : ModelWithClass) (hassumptions : M.assumptions = assumptions_directed_hop) : Prop :=
  ImpossibleOnClassT M

/-- **Survey lower bound [Italiano2022Directed]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: Theorem 6: deterministic.
-- The precondition: a rooted start.
-- The precondition: memory counts the identifier.
-- The precondition: stated for any deterministic algorithm, so it holds with 1-hop communication.
def obligation_lb_Italiano2022Directed_directed_hop_3 (M : Model) (hassumptions : M.assumptions = assumptions_directed_hop) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

-- **Survey optimality**: the measure `memory` of the variant "Directed graphs, 1-hop communication" is gap.  $O(k\\log(k+\\Delta_{out}))$ against $\\Omega(\\log k)$: a factor $k$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Directed graphs, 1-hop communication" is gap.  $O(kD)$ against $\\Omega(k)$ (and $\\Omega(D^2)$ for $k = n$): a factor up to $D$.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: A BFS-based algorithm with $O(\\log(k+\\Delta_{out}))$ bits per agent, as with local communication [Italiano2022Directed].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Does $O(kD)$ improve to $O(k + D^2)$ or $O(k)$ with 1-hop communication?
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end directed_hop

end dispersion

end Claims
