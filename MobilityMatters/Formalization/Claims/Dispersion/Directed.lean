module

public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.Framework.OutsideClass

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `directed` of the family `dispersion`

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

section directed
-- Variant "Directed graphs".
-- Audit #204 (coordinator ruling of 19 Nov 2026).  `obligation_Italiano2022Directed_directed_1`
-- ([Italiano2022Directed] Thm 1(a)): the time is stated since 27 Dec 2026, as O(phi k^2 + m),
-- [Italiano2022Directed] Cor 2 p.5 and p.14 (Thm 1(a) and Table 1 p.2 say O(phi k^2), which
-- fails for phi = 0 against Thm 3).  Memory slot without content
-- (GA-dir-mem).  `obligation_lb_Italiano2022Directed_directed_4` holds by the identifier charge:
-- dBits >= clog2(k + k^2) for every program (DirectedCore:170-172), which is
-- [Italiano2022Directed] Thm 6's own proof (p.5, 'k robots need k distinct IDs'); proof: task 360
-- (extended to directed lb_4).

/-- The variant's assumptions, as the survey records them: communication = local, count = k-le-n, direction = directed, dynamics = static, faults = none, ids = unique, timing = sync. -/
def assumptions_directed : Assumptions :=
  [("communication", "local"), ("count", "k-le-n"), ("direction", "directed"), ("dynamics", "static"), ("faults", "none"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Italiano2022Directed]** (role "best"), on the variant "Directed graphs", under the assumptions communication = local, count = k-le-n, direction = directed, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory \\Theta(\\log(k+\\Delta_{out})), time O(k^2\\Delta_{out}).  Introductory and current best (Theorem 1(b)): DFS with ranked backtracking paths of at most $k-1$ arcs; $O(f k^2\\Delta_{out})$ with $f$ crashes. Optimal memory. -/
-- Reviewed rewriting of the survey's memory (`VALUE_REWRITE`): `\\Theta(\\log(k+\\Delta_{out}))` is read as
-- `\\Theta(\\log(k+\\Delta))`: [Italiano2022Directed] Thm 1(b): since 12 Nov 2026 the
-- variant runs on the directed engine (`Assemble/DirectedAgents.lean`: out-ports only),
-- whose degree parameter `M.degree w` is the maximum out-degree `Δ_out`.
-- Reviewed rewriting of the survey's time (`VALUE_REWRITE`): `O(k^2\\Delta_{out})` is read as
-- `O(k^2\\Delta)`: [Italiano2022Directed] Thm 1(b): since 12 Nov 2026 the variant runs on
-- the directed engine (`Assemble/DirectedAgents.lean`: out-ports only), whose degree
-- parameter `M.degree w` is the maximum out-degree `Δ_out`.
def obligation_Italiano2022Directed_directed_0 (M : Model) (hassumptions : M.assumptions = assumptions_directed) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 ((M.team w + M.degree w)))) (Bound.bigO (fun w => ((M.team w ^ 2) * M.degree w)))

/-- **Survey result [Italiano2022Directed]** (role "other"), on the variant "Directed graphs", under the assumptions communication = local, count = k-le-n, direction = directed, dynamics = static, faults = none, ids = unique, timing = sync: - agents, memory O(k\\log(k+\\Delta_{out})), time O(\\phi k^2).  Theorem 1(a), simulating Kwek's exploration; $O(f \\phi k^2)$ with $f$ crashes. Better when $\\phi < \\Delta_{out}$. -/
-- Restated by review (coordinator, 27 Dec 2026): `O(φ k² + m)` rounds and `O(k log(k + Δ_out))` bits
-- ([Italiano2022Directed] Corollary 2, p. 5).  `deficiency` is `φ` (p. 4) and `arcs` the number `m` of
-- arcs, both pinned at the model (`ROW_BINDINGS`); `M.degree` is the maximum out-degree `Δ_out`.
-- The survey writes `O(φ k²)`, as Theorem 1(a) and Table 1 do; without `m` this is false at `φ = 0`
-- (Theorem 3, p. 4; in Lean `DirectedSimple.not_theorem1a_printed`).  The row asks for some
-- deterministic program, not for the paper's algorithm (exploration of Kwek).
def obligation_Italiano2022Directed_directed_1 (M : Model) (hassumptions : M.assumptions = assumptions_directed) (deficiency : M.World → ℕ) (arcs : M.World → ℕ) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => (M.team w * Nat.log2 ((M.team w + M.degree w)))))
      (Bound.bigO (fun w => deficiency w * M.team w ^ 2 + arcs w))

/-- **Survey lower bound [Italiano2022Directed]** on the measure `time`: at least \\Omega(k).  Bottleneck: distance.   -/
-- The precondition: Theorem 3: deterministic.
-- The precondition: a directed cycle.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the rooted starts, every agent on one node (`Graphs.Rooted` of the instance's start, over `model_directed`): [Italiano2022Directed] Thm 3, p. 4, "Any deterministic algorithm for Dispersion on directed graphs requires Ω(k) rounds", proved on a directed cycle with all k robots on one node.
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Italiano2022Directed_directed_0 (M : Model) (hassumptions : M.assumptions = assumptions_directed) (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w) instances

/-- **Survey lower bound [Italiano2022Directed]** on the measure `time`: at least \\Omega(D^2).  Bottleneck: collaborative tree exploration.   -/
-- The precondition: Theorem 4: deterministic, $k = n$, $D = \\omega(1)$.
-- The precondition: a strongly connected digraph built from a tree, after the exploration bound of [Disser2020General].
-- [Italiano2022Directed] Thm 4, p.5: "For k = n, there exists a directed graph G with n nodes
-- and diameter D with D = ω(1) such that any deterministic algorithm for Dispersion requires
-- Ω(D²) rounds", from [Disser2020General] Thm 2.5 (k = n agents at the root of a tree, each
-- edge replaced by two opposite arcs: strongly connected, directed diameter <= 2h).  Transfer
-- from [DHK] Thm 2.5 argued, not checked; D = ceil(sqrt(log n)) there, so D² = Θ(log n).
-- The class: k = n and the rooted starts ([DHK]'s bound is for a rooted start; the larger
-- solver class strengthens the row).  `M.diameter` is the directed engine's largest directed
-- distance (Directed.lean:19), so the old 'knows only the size ...' comment was wrong.
-- Reviewed row (`REVIEWED_LOWER_BOUNDS` of `scripts/formalize.py`, hub task 204).
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the rooted starts, every agent on one node (`Graphs.Rooted` of the instance's start, over `model_directed`), with k = n: [Italiano2022Directed] Thm 4, p. 5, from [Disser2020General] Thm 2.5 (k = n agents at the root of a tree).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_lb_Italiano2022Directed_directed_1 (M : Model) (hassumptions : M.assumptions = assumptions_directed) (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M (fun w => M.diameter w ^ 2) (fun w => M.team w = M.size w ∧ instances w)

-- **Survey lower bound [Italiano2022Directed]** on the measure `time`: at least \\Omega(k\\cdot\\min\\{k,\\phi\\}).  Bottleneck: no backtracking.  
-- The precondition: Theorem 5: only for algorithms based on DFS traversal.
-- The precondition: deficiency $\\phi > 0$.
-- The bound \\Omega(k\\cdot\\min\\{k,\\phi\\}) mentions quantities the model does not have (it knows only
-- the size, the number of edges, the number of agents and the degree of
-- the instance), so no proposition is stated for it; the survey's own
-- bound is in the text above.

/-- **Survey lower bound [Italiano2022Directed]** on the measure `time`: at least \\text{impossible}.  Bottleneck: no backtracking. -/
-- The precondition: Theorem 2: on some digraphs that are not strongly connected.
-- The precondition: a rooted start at a node from which some node is unreachable.
-- Source: [Italiano2022Directed] Theorem 2 and the Remark after it, p. 4: "It may not always be
-- possible to solve Dispersion on a directed graph that is not strongly connected"; the proof
-- takes a rooted start of n robots on a node u from which some node v is unreachable.  The
-- model admits only strongly connected digraphs; the statement is over
-- `model_directed_outside` (`Survey/Dispersion/DirectedOutside.lean`, class `RootedUnreachable`:
-- k = n, distinct identifiers from [0, k + k^2), rooted at u, some v unreachable from u;
-- `model_directed_outside_not_admitted`, task #43).  `ImpossibleOnClassT`: the class has an
-- instance, and no program disperses on any instance of it.
-- Reviewed row (`CLASS_IMPOSSIBLE_ROWS` of `scripts/formalize.py`, hub task 204, from #43).
def obligation_lb_Italiano2022Directed_directed_3 (M : ModelWithClass) (hassumptions : M.assumptions = assumptions_directed) : Prop :=
  ImpossibleOnClassT M

/-- **Survey lower bound [Italiano2022Directed]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: Theorem 6: deterministic.
-- The precondition: a rooted start.
-- The precondition: memory counts the identifier.
def obligation_lb_Italiano2022Directed_directed_4 (M : Model) (hassumptions : M.assumptions = assumptions_directed) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

-- **Survey optimality**: the measure `memory` of the variant "Directed graphs" is near.  $\\Theta(\\log(k+\\Delta_{out}))$ is achieved; the proved lower bound is $\\Omega(\\log k)$.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Survey optimality**: the measure `time` of the variant "Directed graphs" is gap.  $O(k^2\\Delta_{out})$ versus $\\Omega(k)$ in general; DFS-based algorithms need $\\Omega(k\\min\\{k,\\phi\\})$, which $O(\\phi k^2)$ nearly matches.
-- The survey does not record this measure as tight (gap), so there is no
-- proposition to state; the survey's own words are in the text above.

-- **Open question of the survey**: Close the time gaps; in particular $O((k+f)k\\Delta_{out})$ with $f$ crashes [Italiano2022Directed].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: BFS-based dispersion in the local model, without 1-hop communication [Italiano2022Directed].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Dispersion on dynamic directed graphs, and in semi-synchronous and asynchronous settings [Italiano2022Directed].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end directed

end dispersion

end Claims
