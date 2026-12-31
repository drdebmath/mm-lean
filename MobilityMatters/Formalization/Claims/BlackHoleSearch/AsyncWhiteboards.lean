module

public import MobilityMatters.Formalization.TeamFromInstance.Programs

@[expose] public section

/-!
# The obligations of the survey's claims: the variant `async_whiteboards` of the family `black-hole-search`

GENERATED FILE, by `scripts/formalize.py`.  The survey's results, lower bounds,
optimality claims and open questions of this variant, as propositions over its
model (see `MobilityMatters/Formalization/Framework.lean`).  The family's file
`Formalization/Claims/BlackHoleSearch.lean` imports the files of all its variants.
-/

namespace Claims

open MobilityMatters.Formalization

namespace black_hole_search
-- The survey's problem `black-hole-search`: Black hole search
-- The spec is `MobilityMatters.Problems` / `MobilityMatters.Specs`; the claims below
-- are stated over a model of the family (see `MobilityMatters.Formalization.Framework`).

section async_whiteboards
-- Variant "Asynchronous agents with whiteboards".

/-- The variant's assumptions, as the survey records them: appearance = initial, direction = undirected, dynamics = static, faults = none, marking = whiteboards. -/
def assumptions_async_whiteboards : Assumptions :=
  [("appearance", "initial"), ("direction", "undirected"), ("dynamics", "static"), ("faults", "none"), ("marking", "whiteboards")]

/-- **Survey result [Dobrev2006Searching]** (role "best"), on the variant "Asynchronous agents with whiteboards", under the assumptions appearance = initial, direction = undirected, dynamics = static, faults = none, marking = whiteboards: \\Delta+1 agents, memory -, time O(n^2).  Introductory and current best. -/
-- The agent bound is in the maximum degree `Δ`, so the claim is stated **per
-- degree class** (`degree_class` of `scripts/formalize.py`): for every `d`, an
-- algorithm of at most `(d + 1)` agents meets the goal in every admitted instance
-- of maximum degree at most `d`, with one time constant `C` for every class.
-- The class is asked for only when it has an instance, and the algorithm must
-- admit an instance of it (the inhabitation guard of `Framework.Claim`).
-- Read on every instance, `agents ≤ Δ(w) + c` would cap the team at the least
-- degree of the family plus `c`, which is not the survey's claim
-- (`Survey/BlackHoleSearch/GeneratedShape.lean`).
def obligation_Dobrev2006Searching_async_whiteboards_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  ∃ C : ℕ, ∀ d : ℕ, (∃ w : M.World, M.degree w ≤ d) → ∃ alg : M.Algo, M.agents alg ≤ (d + 1) ∧ (∃ w : M.World, M.admits alg w ∧ M.degree w ≤ d) ∧ ∀ w : M.World, M.admits alg w → M.degree w ≤ d → M.Solves alg w ∧ M.timeBounded alg w ∧ M.time alg w ≤ C * (M.size w ^ 2) + C

/-- **Survey lower bound [Dobrev2006Searching]** on the measure `agents`: at least \\Delta+1.  Bottleneck: agents lost in the black hole.   -/
-- The precondition: generic algorithms without topological knowledge.
-- The precondition: even if $\\Delta$ and $n$ are known.
-- Audit of 24 Oct (`PER_INSTANCE_UNIFORM` of `scripts/formalize.py`): the generator's
-- per-instance statement `∀ alg : M.Algo, ∀ w : M.World, M.agents alg < ((M.degree w + 1)) → ¬ M.Solves alg w` says that the algorithm fails in every
-- instance of the class, which is not the survey's claim: Theorem 3.4 of [Dobrev2006Searching] is a worst case over the graphs of maximum degree at most `Δ` (`3 ≤ Δ ≤ n - 4`), the adversary choosing the graph; per graph the reading is false, since a protocol written for one graph (its map) locates the black hole with two agents (the variant `async-map`).
-- The survey's record: bound "\\Delta+1"; preconditions "generic algorithms without topological knowledge"; "even if $\\Delta$ and $n$ are known".
-- The statement is the uniform one: no algorithm within the bound meets the goal
-- in every admitted instance of the class -- the adversary chooses the instance
-- (`QuestionOn`; `NeedsOmegaOften` for a bound on infinitely many instances).  A
-- proof counts only with a witness that the class is inhabited and that the model
-- is not degenerate (see `QuestionOn`).
def obligation_lb_Dobrev2006Searching_async_whiteboards_0 (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → QuestionOn M (fun w => M.degree w ≤ d) (Bound.atMost (fun _ => d)) Bound.finite Bound.finite Bound.finite

/-- **Survey lower bound [Dobrev2006Searching]** on the measure `time`: at least \\Omega(n^2).  Bottleneck: asynchrony.   -/
-- The precondition: size-optimal generic solutions.
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`), **per degree class**:
-- the obligation is stated for every degree class `d ≥ d₀` over `M.onPrograms (fun alg => M.agents alg ≤ d + 1)`,
-- the programs being asked to solve only the admitted instances of maximum
-- degree at most `d`, which are also the hard instances.  The class: per degree class (11 Nov 2026): for every class `d ≥ d₀`, the programs of at most `d + 1` agents that solve every admitted instance of maximum degree at most `d`; bound by `GeneratedWhiteboardsTime.faithful_lb_time` (`d₀ = 4`).
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_lb_Dobrev2006Searching_async_whiteboards_1 (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → NeedsOmegaTimeT (M.onPrograms (fun alg => M.agents alg ≤ d + 1)) (fun w => (M.size w ^ 2)) (fun w => M.degree w ≤ d)

-- **Survey lower bound [Dobrev2006Searching]** on the measure `agents`: at least \\text{impossible}.  Bottleneck: asynchrony.  
-- The precondition: if $n$ is unknown, or the graph is not 2-connected.
-- The survey records this bound as *impossible*, under preconditions
-- the model cannot state (they restrict the claim to a sub-family or
-- a sub-case), so no proposition is stated for it; the survey's own
-- words are in the text above.

/-- **Survey optimality**: the measure `agents` of the variant "Asynchronous agents with whiteboards" is tight.  $\\Delta+1$. -/
-- The survey records the exact team `Δ + 1`, a quantity of the instance, so the scalar
-- `AgentComplexityIs` does not apply; the tightness is stated per degree class, as its two
-- halves are.  Upper half: [Dobrev2006Searching], Theorem 3.7, p. 15 (Algorithm Ignorance:
-- `Δ + 1` agents, `O(n²)` moves), per degree class.  Lower half: [Dobrev2006Searching],
-- Theorem 3.4, p. 9 (without topological information, `Δ + 1` agents are needed on a
-- graph with `3 ≤ Δ ≤ n - 4`): for every large enough `d`, no team of at most `d`
-- agents meets the goal on every instance of degree at most `d`.
-- The statement is the conjunction of: `obligation_Dobrev2006Searching_async_whiteboards_0`, `obligation_lb_Dobrev2006Searching_async_whiteboards_0`.
def obligation_optimal_agents_async_whiteboards (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  (∃ C : ℕ, ∀ d : ℕ, (∃ w : M.World, M.degree w ≤ d) → ∃ alg : M.Algo, M.agents alg ≤ (d + 1) ∧ (∃ w : M.World, M.admits alg w ∧ M.degree w ≤ d) ∧ ∀ w : M.World, M.admits alg w → M.degree w ≤ d → M.Solves alg w ∧ M.timeBounded alg w ∧ M.time alg w ≤ C * (M.size w ^ 2) + C) ∧ (∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → QuestionOn M (fun w => M.degree w ≤ d) (Bound.atMost (fun _ => d)) Bound.finite Bound.finite Bound.finite)

/-- **Survey optimality**: the measure `time` of the variant "Asynchronous agents with whiteboards" is tight.  $\\Theta(n^2)$ moves. -/
-- The agent bound is in the maximum degree `Δ`, so the claim is stated **per
-- degree class** (`degree_class` of `scripts/formalize.py`): for every `d`, an
-- algorithm of at most `(d + 1)` agents meets the goal in every admitted instance
-- of maximum degree at most `d`, with one time constant `C` for every class.
-- The class is asked for only when it has an instance, and the algorithm must
-- admit an instance of it (the inhabitation guard of `Framework.Claim`).
-- Read on every instance, `agents ≤ Δ(w) + c` would cap the team at the least
-- degree of the family plus `c`, which is not the survey's claim
-- (`Survey/BlackHoleSearch/GeneratedShape.lean`).
-- The precondition on the **programs** (reviewed table `PROGRAM_CLASS`), **per degree class**:
-- the lower half of the obligation is stated for every degree class `d ≥ d₀` over `M.onPrograms (fun alg => M.agents alg ≤ d + 1)`,
-- the programs being asked to solve only the admitted instances of maximum
-- degree at most `d`, which are also the hard instances.  The class: per degree class, as for the lower bound of the variant (size-optimal teams, `d + 1` agents on the class `d`); the upper half already uses at most `d + 1` agents.
-- A restricted lower bound counts only with a solver in the class
-- (`Model.ProgramsMet`).
def obligation_optimal_time_async_whiteboards (M : Model) (hassumptions : M.assumptions = assumptions_async_whiteboards) : Prop :=
  (∃ C : ℕ, ∀ d : ℕ, (∃ w : M.World, M.degree w ≤ d) → ∃ alg : M.Algo, M.agents alg ≤ (d + 1) ∧ (∃ w : M.World, M.admits alg w ∧ M.degree w ≤ d) ∧ ∀ w : M.World, M.admits alg w → M.degree w ≤ d → M.Solves alg w ∧ M.timeBounded alg w ∧ M.time alg w ≤ C * (M.size w ^ 2) + C) ∧ ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → NeedsOmegaTimeT (M.onPrograms (fun alg => M.agents alg ≤ d + 1)) (fun w => (M.size w ^ 2)) (fun w => M.degree w ≤ d)

end async_whiteboards

end black_hole_search

end Claims
