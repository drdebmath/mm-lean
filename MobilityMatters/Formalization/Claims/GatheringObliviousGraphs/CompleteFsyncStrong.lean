module

public import MobilityMatters.Formalization.TeamFromInstance.Omega
public import MobilityMatters.Formalization.TeamFromInstance.OmegaEach

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `complete_fsync_strong` of the family `gathering-oblivious-graphs`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/GatheringObliviousGraphs.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace gathering_oblivious_graphs
-- The survey's problem `gathering-oblivious-graphs`: Gathering by oblivious robots on graphs
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section complete_fsync_strong
-- Variant "Complete graphs, FSYNC, strong multiplicity detection".

/-- The variant's assumptions, as the survey records them: direction = undirected, dynamics = static, faults = none, initial = dispersed, multiplicity = strong, network = complete, scheduler = fsync. -/
def assumptions_complete_fsync_strong : Assumptions :=
  [("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("initial", "dispersed"), ("multiplicity", "strong"), ("network", "complete"), ("scheduler", "fsync")]

/-- **Survey result [Cicerone2021Gathering]** (role "best"), on the variant "Complete graphs, FSYNC, strong multiplicity detection", under the assumptions direction = undirected, dynamics = static, faults = none, initial = dispersed, multiplicity = strong, network = complete, scheduler = fsync: - agents, memory -, time O(\\log k).  Conditions the survey records for this result: the start is not one of the unsolvable ones.  Introductory and current best (Theorems 10 and 11): in the first round every robot moves to an empty node; from then on, the robots outside the smallest class of nodes holding equal towers (the class of larger towers on a tie) move into it. As $p > n-k$, two classes remain until all robots are on one node, and the adversary can do no better than halve the class each round, so $O(\\log(n-k)) = O(\\log k)$ rounds. -/
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the gatherable starts, `Models.solvableStart_complete_fsync_strong`: `2 ≤ k < n` and the least prime factor of `k` exceeds `n − k` ([Cicerone2021Gathering] Theorem 10: "C is gatherable if and only if k is (n − k)–prime"; Theorem 11 is stated on the gatherable starts).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def obligation_Cicerone2021Gathering_complete_fsync_strong_0 (M : Model) (hassumptions : M.assumptions = assumptions_complete_fsync_strong) (instances : M.World → Prop) : Prop :=
  ClaimTOn M instances Bound.finite (Bound.finite) (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.team w)))

/-- **Survey lower bound [Cicerone2021Gathering]** on the measure `time`: at least \\text{impossible}.  Bottleneck: symmetry breaking.   -/
-- The precondition: every start with $k = n$, and every start in which the least prime factor $p$ of $k$ is at most $n-k$ (Theorems 1 and 10).
-- The precondition: all nodes of a complete graph look alike, so an algorithm must send moving robots to empty nodes (Corollary 3); the adversary sends them to $p$ empty nodes, $k/p$ robots on each, and every later move rebuilds such a configuration.
-- The precondition: holds even with strong multiplicity detection and FSYNC.
-- The survey records this bound as *impossible*: no algorithm meets the
-- goal of the variant.  The preconditions above are part of the claim.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the ungatherable starts, `Models.unsolvableStart_complete_fsync_strong`: `2 ≤ k` and `k = n` or the least prime factor of `k` is at most `n − k` ([Cicerone2021Gathering] Theorem 1 p.6: every start with all nodes occupied is ungatherable; Theorem 10 p.13: "C is gatherable if and only if k is (n − k)–prime"; inhabited: `Complete.w4`, two robots on `K₄`).
-- A proof counts only bound to that class, with a witness that it is inhabited.
-- The impossibility is **per instance** (`each`, hub task 266): every algorithm fails on every
-- admitted instance of the class, as the source states it for each start.
def obligation_lb_Cicerone2021Gathering_complete_fsync_strong_0 (M : Model) (hassumptions : M.assumptions = assumptions_complete_fsync_strong) (instances : M.World → Prop) : Prop :=
  ∀ (alg : M.Algo) (w : M.World), M.admits alg w → instances w → ¬ M.Solves alg w

/-- **Survey lower bound [Cicerone2021Gathering]** on the measure `time`: at least \\Omega(\\log k).  Bottleneck: symmetric splitting.   -/
-- The precondition: a complete graph with $F_{\\ell+1}$ nodes and $k = F_\\ell$ robots, $F_\\ell$ a Fibonacci number, on distinct nodes (Theorem 16, Corollary 17).
-- The precondition: the adversary keeps the nodes in classes of equivalent nodes, each of Fibonacci size and holding equal towers, and the smallest class loses at most two Fibonacci indices per round.
-- The precondition: by Theorem 10 this start is solvable only when $F_\\ell$ is prime.
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the Fibonacci starts, `Models.fibStart_complete_fsync_strong`: `k = F_ℓ` robots on `n = F_{ℓ+1}` nodes, `ℓ ≥ 4` ([Cicerone2021Gathering] Theorem 16 p.20: "each gathering algorithm for C_ℓ requires at least ⌈(log_φ(√5·F_{ℓ−1} − 1) − 1)/2⌉ time units", at least `(ℓ − 4)/2` rounds as `F_{ℓ−1} ≥ φ^{ℓ−3}`, and `3(ℓ − 4)/2 + 3 ≥ log₂ F_ℓ`, so one constant `c = 3`; Corollary 17 p.21; the clause is vacuous on the starts with `F_ℓ` composite, which no algorithm solves).
-- A proof counts only bound to that class, with a witness that it is inhabited.
-- The bound holds on **each** instance of the class (`each`, hub task 266): one constant for
-- every algorithm and every instance (`NeedsOmegaTimeEachOn`), as Theorem 16 states it for each
-- `C_ℓ`; the growth reading over the gatherable starts is the open question below.
def obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1 (M : Model) (hassumptions : M.assumptions = assumptions_complete_fsync_strong) (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeEachOn M (fun w => Nat.log2 (M.team w)) instances

-- **Survey optimality**: the measure `time` of the variant "Complete graphs, FSYNC, strong multiplicity detection" is near.  $O(\\log k)$ against $\\Omega(\\log k)$ for $k$ a Fibonacci prime: a $\\log k$ factor for other $k$. [Cicerone2021Gathering] call the algorithm asymptotically optimal (Corollary 18), but their lower-bound starts are solvable only when $k = F_\\ell$ is prime, and it is not known whether there are infinitely many Fibonacci primes. Own observation of this catalogue, not taken from a paper.
-- The survey does not record this measure as tight (near), so there is no
-- proposition to state; the survey's own words are in the text above.

/-- **Open question of the survey**: Does every algorithm need $\\Omega(\\log k)$ epochs on complete graphs for infinitely many $k$, without assuming infinitely many Fibonacci primes? The lower bound of [Cicerone2021Gathering] uses $k = F_\\ell$ robots and $F_{\\ell-1}$ empty nodes, solvable only when $F_\\ell$ is prime. -/
-- Reviewed (hub task 266, `OPEN_STATED` of `scripts/formalize.py`): the question is whether
-- every algorithm that gathers every gatherable start needs `Ω(log k)` epochs on gatherable
-- starts with arbitrarily large `k`, the growth clause of `NeedsOmegaTimeT` on the gatherable
-- class.  [Cicerone2021Gathering] Theorem 16 (p.20) gives the bound only on the starts `C_ℓ`,
-- gatherable only when `F_ℓ` is prime (row `obligation_lb_Cicerone2021Gathering_complete_fsync_strong_1`).
-- The precondition on the **instances** (reviewed table `INSTANCE_CLASS`): the
-- class is a parameter `instances` of the obligation, because the generic model
-- cannot state it.  The class: the gatherable starts, `Models.solvableStart_complete_fsync_strong`: `2 ≤ k < n` and the least prime factor of `k` exceeds `n − k` ([Cicerone2021Gathering] Theorem 10: "C is gatherable if and only if k is (n − k)–prime"; Theorem 11 is stated on the gatherable starts).
-- A proof counts only bound to that class, with a witness that it is inhabited.
def open_complete_fsync_strong_gathering_oblivious_graphs_0 (M : Model) (hassumptions : M.assumptions = assumptions_complete_fsync_strong) (instances : M.World → Prop) : Prop :=
  NeedsOmegaTimeT M (fun w => Nat.log2 (M.team w)) instances

end complete_fsync_strong

end gathering_oblivious_graphs

end Claims
