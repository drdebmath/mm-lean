module

public import MobilityMatters.Formalization.TeamFromInstance.Omega

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `dynamic_global` of the family `dispersion`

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

section dynamic_global
-- Variant "Dynamic graphs with global communication".
-- Audit #206 (coordinator ruling of 19 Nov 2026).
-- `obligation_Saxena2025Balanced_dynamic_global_2`: the k <= n case of [Saxena2025Balanced] Thm 7.2
-- (p.29): for k <= n balanced dispersion (Def 1 p.3) is dispersion, and the proof calls Thm 7.1
-- p.27 (= [Kshemkalyani2020Dynamic] Thm 4, any 1-interval connected graph).  k > n is NOT STATED
-- here (count = k-le-n; no balanced goal on the engine).  [Saxena2025Balanced]'s l-bounded class
-- (Def 3 p.4) is a subclass of the variant's.
-- `obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0`: [Kshemkalyani2020Dynamic] Thm 3 p.5
-- (Omega(k) on 1-interval connected trees of dynamic diameter O(1), adversarial edge changes).
-- The Lean proof (CapTimeLower.lean:256) is the static locality argument on rooted rings with
-- k = n, not [K]'s.  The precondition 'dynamic diameter O(1)' is NOT STATED: M.diameter is the
-- footprint's (DynCap.lean, graphDiameter w.H).  Omega(kT) ([SP] Thm 6.3 p.16) is NOT STATED
-- (graph class).
-- `obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1`: source [Augustine2018Tradeoffs] Thm 2
-- p.6 (with [Kshemkalyani2019Fast]), cited by [Kshemkalyani2020Dynamic] p.2 ('the memory bound of
-- Omega(log k) is from [2, 23]').  The bound is the identifier charge (DynCapCore
-- capLabelCharge): every solver reads labels (DynGlobalMemory not_labelBlind).

/-- The variant's assumptions, as the survey records them: communication = global, count = k-le-n, direction = undirected, dynamics = 1-interval, faults = none, ids = unique, timing = sync. -/
def assumptions_dynamic_global : Assumptions :=
  [("communication", "global"), ("count", "k-le-n"), ("direction", "undirected"), ("dynamics", "1-interval"), ("faults", "none"), ("ids", "unique"), ("timing", "sync")]

/-- **Survey result [Kshemkalyani2020Dynamic]** (role "best"), on the variant "Dynamic graphs with global communication", under the assumptions communication = global, count = k-le-n, direction = undirected, dynamics = 1-interval, faults = none, ids = unique, timing = sync: - agents, memory \\Theta(\\log k), time \\Theta(k).  Conditions the survey records for this result: 1-neighbourhood knowledge.  Introductory and current best. With $f \\le k$ crash faults the same algorithm runs in $O(k - f)$ rounds. -/
def obligation_Kshemkalyani2020Dynamic_dynamic_global_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_global) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.team w))) (Bound.bigO (fun w => M.team w))

/-- **Survey result [Saxena2025PathConnected]** (role "other"), on the variant "Dynamic graphs with global communication", under the assumptions communication = global, count = k-le-n, direction = undirected, dynamics = 1-interval, faults = none, ids = unique, timing = sync: - agents, memory O(\\log\\max(k,T)), time \\Theta(kT).  Conditions the survey records for this result: 1-hop visibility; knows $T$ (for termination).  $T$-path connected graphs: every pair of nodes shares a connected component at least once in every window of $T$ rounds, so the graph may be disconnected in some rounds. Impossible on connectivity-time graphs (union of $T$ consecutive rounds connected) for $k \\ge 3$. -/
-- The case T = 1 of [Saxena2025PathConnected] Thm 7.1 (p.22: "solves explicit dispersion
-- for k <= n agents in Theta(k*T) rounds using O(log max(k,T)) bits ... with global
-- communication, 1-hop visibility and knowledge of T"); [SP] p.3: the three connectivity
-- definitions agree at T = 1, the variant's 1-interval connected graphs.  At T = 1 the bounds
-- are O(log k) bits and O(k) rounds; knowledge of T = 1 is hard-coded.  General T is NOT
-- STATED: the engine has no T-path connected reading (hub task 206, R2 Option A).
def obligation_Saxena2025PathConnected_dynamic_global_1 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_global) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.team w))) (Bound.bigO (fun w => M.team w))

/-- **Survey result [Saxena2025Balanced]** (role "other"), on the variant "Dynamic graphs with global communication", under the assumptions communication = global, count = k-le-n, direction = undirected, dynamics = 1-interval, faults = none, ids = unique, timing = sync: - agents, memory O(\\log n), time O(k).  Conditions the survey records for this result: 1-hop visibility; $\\ell$-bounded 1-interval connected; any $k$, including $k > n$.  **Balanced** dispersion: every node ends with $\\lfloor k/n\\rfloor$ or $\\lceil k/n\\rceil$ agents. Impossible on temporally connected graphs even with unbounded memory and full visibility. -/
def obligation_Saxena2025Balanced_dynamic_global_2 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_global) : Prop :=
  ClaimT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.size w))) (Bound.bigO (fun w => M.team w))

/-- **Survey lower bound [Kshemkalyani2020Dynamic]** on the measure `time`: at least \\Omega(k).  Bottleneck: adversarial edge changes.  On a 1-interval connected tree with dynamic diameter $O(1)$, even with unbounded memory. $\\Omega(kT)$ on $T$-path connected graphs [Saxena2025PathConnected]. -/
-- The precondition: a 1-interval connected dynamic tree with dynamic diameter $O(1)$.
-- The precondition: even with unbounded memory and global communication.
-- The precondition: $\\Omega(kT)$: $T$-path connected graphs, even with full visibility and known $k$, $n$, $T$.
def obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_0 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_global) : Prop :=
  NeedsOmegaTimeT M (fun w => M.team w)

/-- **Survey lower bound [Kshemkalyani2020Dynamic]** on the measure `memory`: at least \\Omega(\\log k).  Bottleneck: symmetry breaking.   -/
-- The precondition: deterministic.
-- The precondition: all agents have the same memory bound.
-- The precondition: an initial configuration with co-located agents (rooted suffices).
-- The precondition: memory counts the identifier.
def obligation_lb_Kshemkalyani2020Dynamic_dynamic_global_1 (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_global) : Prop :=
  NeedsOmegaT M (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

/-- **Survey optimality**: the measure `memory` of the variant "Dynamic graphs with global communication" is tight.  $\\Theta(\\log k)$. -/
def obligation_optimal_memory_dynamic_global (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_global) : Prop :=
  ThetaBoundT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.team w))) (Bound.bigO (fun w => M.team w)) (fun alg w => M.bits alg w) (fun w => Nat.log2 (M.team w))

/-- **Survey optimality**: the measure `time` of the variant "Dynamic graphs with global communication" is tight.  $\\Theta(k)$; $\\Theta(kT)$ in the $T$-path connected model. -/
def obligation_optimal_time_dynamic_global (M : Model) (hassumptions : M.assumptions = assumptions_dynamic_global) : Prop :=
  ThetaBoundTimeT M Bound.finite (Bound.finite) (Bound.bigO (fun w => Nat.log2 (M.team w))) (Bound.bigO (fun w => M.team w)) (fun w => M.team w)

-- **Open question of the survey**: Byzantine agents on dynamic graphs [Kshemkalyani2020Dynamic].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

-- **Open question of the survey**: Memory $O(\\log k)$ instead of $O(\\log\\max(k,T))$ on $T$-path connected graphs when $T$ need not be known [Saxena2025PathConnected].
-- The question does not name a measure the model can state, so it is
-- recorded as text only.

end dynamic_global

end dispersion

end Claims
